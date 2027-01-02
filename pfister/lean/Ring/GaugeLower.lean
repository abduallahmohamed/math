import Ring.GaugeSmooth

noncomputable section
open scoped Matrix
namespace Dust.Spectral

def gaugeSlot (g : Metric) (a l j : Index) (x : Space) :=
  partialD a (fun y => g y l j) x - partialD j (fun y => g y a l) x / 2

variable {f : Dust.Fields}

theorem gi_symmetric (hs : ∀ x i j, f.g x i j = f.g x j i)
    (hinv : ∀ x, f.g x * f.gi x = 1) (x : Space) (i j : Index) :
    f.gi x i j = f.gi x j i := by
  have ht : (f.g x)ᵀ = f.g x := Matrix.ext (fun a b => hs x b a)
  have hl : (f.gi x)ᵀ * f.g x = 1 := by
    simpa only [Matrix.transpose_mul, ht, Matrix.transpose_one] using
      congrArg Matrix.transpose (hinv x)
  have he : (f.gi x)ᵀ = f.gi x := by
    calc
      _ = (f.gi x)ᵀ * (f.g x * f.gi x) := by rw [hinv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  exact congrArg (fun M => M j i) he

/-- Lower the free connection index first, then interchange the two
contracted indices using symmetry of the inverse. -/
theorem gauge_lower (hs : ∀ x i j, f.g x i j = f.g x j i)
    (hinv : ∀ x, f.g x * f.gi x = 1) (j : Index) (x : Space) :
    f.gaugeCovector j x = ∑ a, ∑ l, f.gi x a l * gaugeSlot f.g a l j x := by
  have hc (a l : Index) : (∑ k, f.g x j k * f.Γ k a l x) =
      (partialD a (fun y => f.g y j l) x + partialD l (fun y => f.g y j a) x -
        partialD j (fun y => f.g y a l) x) / 2 := by
    let v : Vec := fun m => partialD a (fun y => f.g y m l) x +
      partialD l (fun y => f.g y m a) x - partialD m (fun y => f.g y a l) x
    have hv : f.g x *ᵥ f.gi x *ᵥ v = v := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    simp only [Dust.Fields.Γ, ← mul_div_assoc, ← Finset.sum_div]
    exact congrArg (fun z : ℝ => z / 2) (congrFun hv j)
  let T := fun a l => f.gi x a l * gaugeSlot f.g a l j x
  have ht : f.gaugeCovector j x = ∑ a, ∑ l, (T a l + T l a) / 2 := by
    simp only [Dust.Fields.gaugeCovector, lower, Dust.Fields.contracted, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [mul_left_comm (f.g x j _) (f.gi x a l), ← Finset.mul_sum, hc]
    have sym (p q : Index) : (fun y => f.g y p q) = (fun y => f.g y q p) :=
      funext fun y => hs y p q
    unfold T gaugeSlot
    rw [gi_symmetric hs hinv x l a, sym j l, sym j a, sym l a]
    ring
  rw [ht]
  simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a l => T l a), add_self_div_two]

end Dust.Spectral
