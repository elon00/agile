import LeanVerify.Invariants
namespace LeanVerify
theorem agile_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : agileMint st amt val = none := by
  simp [agileMint, hLock]

theorem agile_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * agileUnitCostWei) : agileMint st amt val = none := by
  unfold agileMint
  simp [Nat.not_le_of_lt hUnder]

theorem agile_zero_owner_rejected (st : ContractState) :
    agileAcceptOwner st 0 = none := by
  simp [agileAcceptOwner]
end LeanVerify
