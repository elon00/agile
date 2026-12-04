import LeanVerify.Correctness
namespace LeanVerify
def agileInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (agileMint agileInit 2 (2 * agileUnitCostWei)).isSome = true := by decide
example : agileMint { agileInit with locked := 2 } 1 agileUnitCostWei = none := by decide
example : agileAcceptOwner agileInit 0 = none := by decide
end LeanVerify
