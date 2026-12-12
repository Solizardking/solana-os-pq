//! Verification-only SBF canary. No writable accounts, transfers, or custody.
use solana_account_info::AccountInfo;
use solana_address::Address;
use solana_program_error::{ProgramError, ProgramResult};
use solana_falcon512::{Falcon512Pubkey,Falcon512Signature};
use solana_xmss::{Signature as XmssSignature,VerifyingKey};
#[cfg(not(feature = "no-entrypoint"))]
solana_program_entrypoint::entrypoint!(process);
/// Two readonly fixture accounts: raw key and signature. Instruction contains
/// local scheme tag + 32-byte digest. Tags are NOT registry IDs.
pub fn process(_: &Address, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [key,sig] = accounts else { return Err(ProgramError::InvalidArgument); };
    if accounts.iter().any(|a| a.is_writable || a.is_signer || a.executable) || key.key == sig.key {
        return Err(ProgramError::InvalidArgument);
    }
    let key = key.try_borrow_data()?;
    let sig = sig.try_borrow_data()?;
    verify_bytes(&key,&sig,data)
}
pub fn verify_bytes(key: &[u8],sig: &[u8],data: &[u8]) -> ProgramResult {
    let (&tag,rest) = data.split_first().ok_or(ProgramError::InvalidInstructionData)?;
    let digest: &[u8;32] = rest.try_into().map_err(|_| ProgramError::InvalidInstructionData)?;
    let invalid = || ProgramError::InvalidInstructionData;
    match tag {
        1 if key.len()==897 && sig.len()==666 => {
            let pk=Falcon512Pubkey::<false>::try_from(key).map_err(|_| invalid())?;
            let s=Falcon512Signature::try_from(sig).map_err(|_| invalid())?;
            if s.verify(digest,&pk) { Ok(()) } else { Err(invalid()) }
        }
        2 if key.len()==41 && sig.len()==1037 => {
            let pk=VerifyingKey::ref_from_bytes(key).map_err(|_| invalid())?;
            let s=XmssSignature::ref_from_bytes(sig).map_err(|_| invalid())?;
            if s.leaf()>=256 { return Err(invalid()); }
            pk.verify(digest,s).map_err(|_| invalid())
        }
        _ => Err(invalid())
    }
}
