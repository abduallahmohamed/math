import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries

namespace Density

def count (Y : ℕ) : ℕ :=
  ((Finset.range (Y+1)).filter (fun n => n%84=17 ∧ Squarefree n)).card

noncomputable def main (X : ℕ) : ℝ :=
  Real.sqrt X / 84 * (∏' p : Nat.Primes, if (p:ℕ) ∣ 84 then (1:ℝ) else 1 - 1 / (p.val:ℝ)^2)

end Density
