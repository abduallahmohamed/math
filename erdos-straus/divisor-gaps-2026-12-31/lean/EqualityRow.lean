import RowData

namespace Counts

def EqualityRow (d : Data) : Prop :=
  Valid d ∧ ∃ K c : ℕ, IntegralGap.Kernel (Nat.gcd (Nat.gcd d.n d.m) (d.p*d.z)) K ∧
    4*d.R+c=d.p ∧ 6*K=7*c+11

end Counts
