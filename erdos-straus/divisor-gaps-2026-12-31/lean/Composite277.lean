import Prime536
import Mathlib.FieldTheory.Finite.Basic
namespace Records.Input277
set_option maxRecDepth 4096 in
theorem composite : ¬p.Prime := by
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have n : ((2:ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by decide)
  have e := ZMod.pow_card_sub_one_eq_one n
  rw [← Input536.mp_spec p 2 930 _ (by decide +kernel)] at e
  have v := congrArg ZMod.val e
  rw [ZMod.val_natCast] at v
  exact (by decide +kernel : Input536.mp p 2 930 (p-1)%p ≠ 1)
    (v.trans ((ZMod.val_one_eq_one_mod p).trans (by decide)))
#print axioms composite
end Records.Input277
