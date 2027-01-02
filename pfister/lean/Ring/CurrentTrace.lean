import Ring.SpatialMass
import Ring.ConnectionTrace
noncomputable section
open Real Filter Topology
open scoped ContDiff
namespace Dust.Spectral

def massCurrent (f : Dust.Fields) (x : Space) : Space :=
  fun i => √(-(f.g x).det) * f.rho x * f.u x i.succ

structure CurrentRegular (f : Dust.Fields) : Prop where
  symm : ∀ x i j, f.g x i j = f.g x j i
  inverse : ∀ x, f.g x * f.gi x = 1
  negative : ∀ x, (f.g x).det < 0
  metric : ∀ i j, ContDiff ℝ ∞ (fun x => f.g x i j)
  velocity : ∀ i, ContDiff ℝ ∞ (fun x => f.u x i)
  density : ContDiff ℝ ∞ f.rho

variable {f : Dust.Fields}

theorem CurrentRegular.trace (h : CurrentRegular f) (x : Space) :
    DifferentiableAt ℝ (massCurrent f) x ∧
    (f.continuity x = 0 ↔ LinearMap.trace ℝ Space (fderiv ℝ (massCurrent f) x).toLinearMap = 0) := by
  have hd := (RelMotion.tensor_det_smooth (G:=f.g) (x:=x)
    (fun i j => (h.metric i j).contDiffAt)).neg.sqrt (neg_ne_zero.mpr (h.negative x).ne)
  have hu (i : Index) := (h.velocity i).differentiable (by simp) x
  have hr := h.density.differentiable (by simp) x
  let C (i : Index) := fun y => √(-(f.g y).det) * f.rho y * f.u y i
  have hc : HasFDerivAt (massCurrent f)
      (ContinuousLinearMap.pi (fun i : Fin 3 => fderiv ℝ (C i.succ) x)) x :=
    hasFDerivAt_pi.mpr fun i =>
      (((hd.differentiableAt (by simp)).mul hr).mul (hu i.succ)).hasFDerivAt
  refine ⟨hc.differentiableAt,?_⟩
  rw [f.continuity_iff_weighted (h.symm x) (h.inverse x)
    (fun i j => (h.metric i j).differentiable (by simp) x) (h.negative x) hr hu,hc.fderiv,
    LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3))]
  have hz : spacePart (basis 0) = 0 := by ext i; simp [spacePart,basis]
  have hs (i : Fin 3) : spacePart (basis i.succ) = Pi.single i 1 := by
    ext j
    simp [spacePart,basis,Pi.single_apply]
  change (∑ i : Fin 4, partialD i (C i) x) = 0 ↔ _
  rw [Fin.sum_univ_succ]
  simp [partialD,hz,hs,Matrix.trace]

theorem CurrentRegular.vacuum (h : CurrentRegular f) (hp : ∀ y, 0 ≤ f.rho y)
    {x : Space} (hx : f.rho x = 0) : f.continuity x = 0 := by
  have hm : IsLocalMin f.rho x := Eventually.of_forall (fun y => hx.trans_le (hp y))
  unfold Dust.Fields.continuity
  apply Finset.sum_eq_zero
  intro i _
  rw [partialD_prod (h.density.differentiable (by simp) x)
    ((h.velocity i).differentiable (by simp) x)]
  simp [hx,partialD,hm.fderiv_eq_zero]
end Dust.Spectral
