import Ring.DiskBand
import Ring.ThinC1
open Set Metric Dust.Finite
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 900000

lemma uniform_motion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : Plane → E →L[ℝ] Plane) (hc : ∀ x, ContDiff ℝ 1 (fun p => L p x)) :
    ∃ H : ℝ, 0 < H ∧ ∀ x : E, ‖x‖ ≤ 1 →
      (∀ p ∈ ball 0 3, ‖L p x‖ ≤ H) ∧
      (∀ p ∈ ball 0 3, ∀ q ∈ ball 0 3, ‖L p x - L q x‖ ≤ H*‖p-q‖) := by
  let S := closedBall (0:Plane) 3
  have hs : IsCompact S := isCompact_closedBall _ _
  let D : S × S → E →L[ℝ] Plane := fun z =>
    ‖z.1.val-z.2.val‖⁻¹ • (L z.1.val - L z.2.val)
  have hd (x : E) : ∃ C, ∀ z, ‖D z x‖ ≤ C := by
    obtain ⟨K,hK⟩ := (hc x).contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) hs
    refine ⟨K,fun z => ?_⟩
    simp only [D,smul_apply,sub_apply,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_norm]
    have h := hK.dist_le_mul z.1 z.1.property z.2 z.2.property
    rw [dist_eq_norm,dist_eq_norm] at h
    by_cases hz : ‖z.1.val-z.2.val‖ = 0
    · simp [hz]
    exact (inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr
      (by rw [mul_comm]; exact h)
  obtain ⟨B,hB⟩ := banach_steinhaus (g := D) hd
  have hv (x : E) : ∃ C, ∀ p : S, ‖L p.val x‖ ≤ C := by
    obtain ⟨C,h⟩ := hs.exists_bound_of_continuousOn (hc x).continuous.continuousOn
    exact ⟨C,fun p => h _ p.property⟩
  obtain ⟨A,hA⟩ := banach_steinhaus (g := fun p : S => L p.val) hv
  refine ⟨max 1 (max A B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x hx => ⟨?_,?_⟩⟩
  · intro p hp
    exact ((L p).le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans
      ((hA ⟨p,ball_subset_closedBall hp⟩).trans (by simp)))
  intro p hp q hq
  by_cases he : p = q
  · simp [he]
  let z : S × S := (⟨p,ball_subset_closedBall hp⟩,⟨q,ball_subset_closedBall hq⟩)
  have hb := ((D z).le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans
    ((hB z).trans (show B ≤ max 1 (max A B) by simp)))
  simp only [D,z,smul_apply,sub_apply,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_norm] at hb
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he)),mul_comm] at hb
  exact hb

abbrev ForceParam := Pair × Coeff
variable {r : ℝ}
def realAt (h : 1 < r) (p : Plane) : Coeff →L[ℝ] ℝ :=
  Complex.reCLM.comp ((BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed h))

def motionAt (hr : 1 < r-1) (p : Plane) : ForceParam →L[ℝ] Plane :=
  let h : 1 < r := by linarith
  let L := realAt h p
  xy.symm.toContinuousLinearMap.comp (((L.prodMap L).comp (trimOp h)).comp
    (ContinuousLinearMap.fst ℝ Pair Coeff))

lemma motion_smooth (hr : 1 < r-1) (x : ForceParam) :
    ContDiff ℝ 1 (fun p => motionAt hr p x) := by
  let y := trimOp (show 1 < r by linarith) x.1
  exact xy.symm.contDiff.comp ((Complex.reCLM.contDiff.comp (embed_c1 hr y.1)).prodMk
    (Complex.reCLM.contDiff.comp (embed_c1 hr y.2)))

lemma motion_eq {hr : 1 < r-1} {x : ForceParam} {u : XY → XY}
    (hx : ShapeRep hr u x.1) (p : Plane) :
    p + motionAt hr p x = xy.symm (deform (trim u) (xy p)) := by
  obtain ⟨h₁,h₂⟩ := trim_rep hx p
  apply xy.injective
  rw [map_add,xy.apply_symm_apply]
  unfold motionAt
  simp [deform]
  exact Prod.ext (congrArg Complex.re h₁) (congrArg Complex.re h₂)
end Dust.Spectral
