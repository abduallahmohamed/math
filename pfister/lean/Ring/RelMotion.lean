import Ring.Field
import Ring.ExtendedBranch

/-! Pointwise projected motion in the Cartesian frame at azimuth zero.
Here indices 1 and 3 are radial and vertical. The flat centripetal term
belongs to coordinate acceleration in this frame. -/
noncomputable section
namespace Dust.RelMotion
open Dust.Finite
set_option maxHeartbeats 900000

def flat : Tensor := Matrix.diagonal ![-1,1,1,1]

def velocity (δ R b : ℝ) (V : XY) : Vec := ![1,δ*V.1,δ*R*b,δ*V.2]

/-- The regular part of the Cartesian connection, with the exact inverse metric. -/
def scaledΓ (H : Metric) (gi : Tensor) (x : Space) (i j k : Index) : ℝ :=
  (∑ l, gi i l * (partialD j (fun y => H y l k) x +
    partialD k (fun y => H y l j) x - partialD l (fun y => H y j k) x)) / 2

def project (Γ : Index → Index → Index → ℝ) (v : Vec) (i : Index) :=
  ∑ j, ∑ k, (Γ i j k - v i * Γ 0 j k) * v j * v k

/-- The projected connection has an exact factor δ², without dividing at zero. -/
theorem factor (F : Fields) (H : Metric) (δ : ℝ) (x : Space)
    (hg : ∀ y i j, F.g y i j = flat i j + δ^2 * H y i j)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x) (v : Vec) (i : Index) :
    project (fun a b c => F.Γ a b c x) v i =
      δ^2 * project (scaledΓ H (F.gi x) x) v i := by
  have dp (a b c : Index) : partialD a (fun y => F.g y b c) x =
      δ^2 * partialD a (fun y => H y b c) x := by
    simp only [partialD,hg,fderiv_const_add,fderiv_const_mul (hd b c)]
    rfl
  have dΓ (a b c : Index) : F.Γ a b c x = δ^2 * scaledΓ H (F.gi x) x a b c := by
    unfold Fields.Γ scaledΓ
    rw [← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [dp,dp,dp]
    ring
  unfold project
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [dΓ]
  ring

private lemma time_zero (f : Space → ℝ) (x : Space) : partialD 0 f x = 0 := by
  have h : spacePart (basis 0) = 0 := by
    ext i
    fin_cases i <;> simp [spacePart,basis]
  rw [partialD,h,map_zero]

lemma static_project (H : Metric) (x : Space) (R b : ℝ) (V : XY)
    (i : Index) (hi : i ≠ 0) :
    project (scaledΓ H flat x) (velocity 0 R b V) i =
      -(partialD i (fun y => H y 0 0) x) / 2 := by
  have hv : velocity 0 R b V = basis 0 := by
    ext j
    fin_cases j <;> simp [velocity,basis]
  rw [hv]
  have hdiag : (![-1,1,1,1] : Vec) i = 1 := by fin_cases i <;> simp_all
  simp [project,basis,Pi.single_apply,hi,scaledΓ,time_zero,flat,
    Matrix.diagonal_apply,hdiag]

/-- The pair added to the scaled material acceleration in the motion equation. -/
def force (H : Metric) (gi : Tensor) (x : Space) (ε δ R b : ℝ) (V : XY) : XY :=
  let v := velocity δ R b V
  let a := project (scaledΓ H gi x) v
  (ε * a 1 - ε * R * b^2, ε * a 3)

/-- With the zero-strength clock the force is the Newtonian gradient term
minus the axial spin term, including the physical-to-label factor ε. -/
theorem force_zero (H : Metric) (x : Space) (V : XY) {ε R t : ℝ}
    (he : 0 < ε) (hR : 0 < R) (ht : 0 ≤ t) :
    force H flat x ε 0 R (Real.sqrt (t/ε) / R^2) V =
      (-(ε/2) * partialD 1 (fun y => H y 0 0) x - t/R^3,
       -(ε/2) * partialD 3 (fun y => H y 0 0) x) := by
  unfold force
  dsimp only
  rw [static_project _ _ _ _ _ 1 (by decide),static_project _ _ _ _ _ 3 (by decide),
    div_pow,Real.sq_sqrt (div_nonneg ht he.le)]
  apply Prod.ext <;> dsimp <;> field_simp

/-- Recover the projected Cartesian equation for nonzero strength.
The radial coordinate acceleration contributes the centripetal term. -/
theorem force_physical (F : Fields) (H : Metric) (x : Space) (ε R b : ℝ) (V : XY)
    {δ : ℝ} (hδ : δ ≠ 0)
    (hg : ∀ y i j, F.g y i j = flat i j + δ^2 * H y i j)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x) :
    let v := velocity δ R b V
    let a := project (fun i j k => F.Γ i j k x) v
    force H (F.gi x) x ε δ R b V =
      (ε / δ^2 * (a 1 - R * (δ*b)^2), ε / δ^2 * a 3) := by
  intro v a
  unfold force
  dsimp only [a]
  rw [factor F H δ x hg hd v 1,factor F H δ x hg hd v 3]
  apply Prod.ext <;> dsimp only [v] <;> field_simp

open Dust.Clock Dust.Spectral in
/-- Once the TT field has the Newtonian gradient, the zero-strength
motion residual vanishes exactly when the pointwise Newton balance holds. -/
theorem motion_zero (H : Metric) (x : Space) (V : XY) (u : XY → XY) (y : XY)
    {ε t : ℝ} (he : 0 < ε) (ht : 0 ≤ t)
    (hR : 0 < 1 + ε * (deform u y).1)
    (hgrad : (-(ε/2) * partialD 1 (fun z => H z 0 0) x,
      -(ε/2) * partialD 3 (fun z => H z 0 0) x) = ringField ε u y) :
    let R := 1 + ε * (deform u y).1
    speedSq y • turnAccel (deform u) y +
      force H flat x ε 0 R (Real.sqrt (t/ε) / R^2) V = 0 ↔
    speedSq y • turnAccel (deform u) y + ringField ε u y = (t/R^3,0) := by
  intro R
  have hf : force H flat x ε 0 R (Real.sqrt (t/ε) / R^2) V =
      ringField ε u y - (t/R^3,0) := by
    rw [force_zero H x V he hR ht,← hgrad]
    exact Prod.ext rfl (sub_zero _).symm
  rw [hf,← add_sub_assoc,sub_eq_zero]

end Dust.RelMotion
