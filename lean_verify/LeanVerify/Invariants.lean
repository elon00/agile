import LeanVerify.Transitions
namespace LeanVerify
def agileSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= agileMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
