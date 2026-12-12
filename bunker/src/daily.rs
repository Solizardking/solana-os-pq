//! Pure UTC-day budget transition. Time is a caller-supplied model input.
//! Never use as a substitute for trusted runtime Clock or atomic settlement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BudgetError { Invalid, Clock, Limit }
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DailyBudget { limit: u64, spent: u64, last: u64 }
impl DailyBudget {
    pub fn new(limit: u64) -> Result<Self,BudgetError> {
        if limit == 0 { return Err(BudgetError::Invalid); }
        Ok(Self { limit, spent:0, last:0 })
    }
    pub fn limit(self) -> u64 { self.limit }
    pub fn spent(self) -> u64 { self.spent }
    pub fn last_timestamp(self) -> u64 { self.last }
    /// Pure: rejection cannot change the original budget.
    pub fn debit(self, amount: u64, unix_timestamp: i64) -> Result<Self,BudgetError> {
        let now = u64::try_from(unix_timestamp).map_err(|_| BudgetError::Clock)?;
        if now < self.last { return Err(BudgetError::Clock); }
        if amount == 0 || self.limit == 0 || self.spent > self.limit { return Err(BudgetError::Invalid); }
        let prior = if now / 86400 == self.last / 86400 { self.spent } else { 0 };
        if amount > self.limit - prior { return Err(BudgetError::Limit); }
        Ok(Self { limit:self.limit, spent:prior + amount, last:now })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shared_vectors() {
        for line in include_str!("../formal/daily-vectors.txt").lines() {
            let n: Vec<u64> = line.split_whitespace().map(|s|s.parse().unwrap()).collect();
            assert_eq!(n.len(),7);
            let [limit,spent,last,amount,now,ok,next] = n[..] else { unreachable!() };
            let budget=DailyBudget{limit,spent,last};
            let result=budget.debit(amount, i64::try_from(now).unwrap());
            if ok == 1 {
                let after=result.unwrap();
                assert_eq!((after.limit,after.spent,after.last),(limit,next,now),"{line}");
            } else { assert!(result.is_err(),"{line}"); }
        }
    }
    #[test]
    fn negative_time_and_full_u64() {
        let b=DailyBudget::new(u64::MAX).unwrap();
        assert_eq!(b.debit(1,-1),Err(BudgetError::Clock));
        let full=b.debit(u64::MAX,1).unwrap();
        assert_eq!(full.debit(1,2),Err(BudgetError::Limit));
        assert_eq!(full.debit(1,86400).unwrap().spent(),1);
    }
}
