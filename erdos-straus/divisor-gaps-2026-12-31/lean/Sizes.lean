import Records
namespace Records
def digits (v d : ℕ) : Prop := 10^(d-1) ≤ v ∧ v < 10^d
instance (v d : ℕ) : Decidable (digits v d) := by unfold digits; infer_instance
namespace Input61
theorem lengths : digits p 61 ∧ digits n 61 ∧ digits m 65 ∧ digits (p*z) 182 := by decide +kernel
end Input61
namespace Input277
theorem lengths : digits p 277 ∧ digits n 276 ∧ digits m 281 ∧ digits (p*z) 829 := by decide +kernel
end Input277
namespace Input536
theorem lengths : digits p 536 ∧ digits n 535 ∧ digits m 1068 ∧ digits (p*z) 1073 := by decide +kernel
theorem construction : 251*n=z+9*1499 ∧ m*(9*1499)=n*z ∧ p%840=1 := by decide +kernel

def initialLcm : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (initialLcm n) (n+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem input : p=1+60*initialLcm 1229 := by decide +kernel
end Input536
#print axioms Input61.lengths
#print axioms Input277.lengths
#print axioms Input536.lengths
#print axioms Input536.input
#print axioms Input536.construction
end Records
