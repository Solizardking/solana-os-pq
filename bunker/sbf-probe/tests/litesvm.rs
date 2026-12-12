use litesvm::LiteSVM;
use sv_account::Account;
use sv_address::Address;
use sv_instruction::{AccountMeta,Instruction};
use sv_keypair::Keypair;
use sv_signer::Signer;
use sv_transaction::Transaction;
use pqcrypto_falcon::falcon512;
use pqcrypto_traits::sign::{PublicKey as _,DetachedSignature as _};
use solana_xmss::SigningKey;

#[test]
fn measure_native_verifiers() {
    let so = std::env::var("BUNKER_PROBE_SO").expect("build fresh SBF and set BUNKER_PROBE_SO");
    let mut svm=LiteSVM::new();
    let program=Address::new_from_array([77;32]);
    svm.add_program_from_file(program,so).unwrap();
    let payer=Keypair::new();
    svm.airdrop(&payer.pubkey(),1_000_000_000).unwrap();
    let digest=[7;32];
    let (pk,sk)=falcon512::keypair();
    let signature=falcon512::detached_sign(&digest,&sk);
    let mut fwire=vec![0;666];
    fwire[..signature.as_bytes().len()].copy_from_slice(signature.as_bytes());
    let tmp=tempfile::tempdir().unwrap();
    let mut xmss=SigningKey::create(tmp.path().join("probe.key")).unwrap();
    let xsig=xmss.sign(&digest).unwrap();
    let xkey=xmss.verifying_key().as_bytes().to_vec();
    let cases=[(1,pk.as_bytes().to_vec(),fwire),(2,xkey,xsig.as_bytes().to_vec())];
    for (tag,key,sig) in cases {
        let ka=Keypair::new().pubkey();
        let sa=Keypair::new().pubkey();
        for (address,data) in [(ka,key),(sa,sig)] {
            svm.set_account(address,Account { lamports: svm.minimum_balance_for_rent_exemption(data.len()),
                data,owner:Address::new_from_array([0;32]),..Default::default() }).unwrap();
        }
        let before_k=svm.get_account(&ka).unwrap();
        let before_s=svm.get_account(&sa).unwrap();
        for valid in [true,false] {
            svm.expire_blockhash();
            let mut data=vec![tag];
            data.extend_from_slice(if valid { &digest } else { &[8;32] });
            let ix=Instruction { program_id:program,accounts:vec![AccountMeta::new_readonly(ka,false),
                AccountMeta::new_readonly(sa,false)],data };
            let tx=Transaction::new_signed_with_payer(&[ix],Some(&payer.pubkey()),&[&payer],svm.latest_blockhash());
            let result=svm.send_transaction(tx);
            if valid {
                let meta=result.expect("valid signature must pass SBF");
                println!("scheme_tag={tag} compute_units={}",meta.compute_units_consumed);
            } else { assert!(result.is_err(),"wrong digest must reject"); }
            assert_eq!(svm.get_account(&ka).unwrap(),before_k);
            assert_eq!(svm.get_account(&sa).unwrap(),before_s);
        }
    }
}
