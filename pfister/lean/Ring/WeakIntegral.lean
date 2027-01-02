import Ring.ActualIntegral
import Ring.MaskMass
import Ring.UniformForce

noncomputable section
open MeasureTheory Metric Set Dust.Force Dust.Finite
namespace Dust.Spectral

private theorem flat_sample_bound {u : XY → XY} {k : NNReal} {s : Set XY}
    (h : LocalChart u k s) (a b : ℝ) :
    SampleBound u s (flatPart a b) (‖a‖+‖b‖) := by
  have hm := h.forward.continuous.measurable
  refine ⟨by positivity,by intro p; unfold sample flatPart; fun_prop,?_⟩
  intro p hp q hq hn
  have hx := h.log_sample.1.bound p hp q hq hn
  have hz := h.log_sample.2.bound p hp q hq hn
  rw [one_mul] at hx hz
  have he : sample (deform u) (flatPart a b) q (deform u p) =
      a * sample (deform u) (fun _ => flatX) q (deform u p) +
      b * sample (deform u) (fun _ => flatZ) q (deform u p) := by
    simp only [sample,flatPart,flatX,flatZ,add_div,mul_div_assoc]
  rw [he,add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

/-- The disk kernels with zero-extended weights give the signed fields,
including at targets inside the source disk. -/
theorem weak_integral {u : XY → XY} {k : NNReal} {w : XY → ℝ} {W e a b : ℝ}
    {X : Plane → Plane} {g : Plane → ℝ} (h : LocalChart u k (closedRegion (3/2)))
    (hw : Measurable w) (hW : 0 ≤ W) (hb : ∀ q ∈ closedRegion (3/2), ‖w q‖ ≤ W)
    (he : 0 < e) (he' : e ≤ 1/24) (hu : a^2+b^2 ≤ 1)
    (hx : ∀ q, X q = xy.symm (deform u (xy q)))
    (hg : ∀ q, g q = (closedRegion (3/2)).indicator w (xy q))
    (p : Plane) (hp : p ∈ ball 0 3) :
    (∫ q in ball 0 3, kernel e a b X g p q) =
      signedField u (closedRegion (3/2)) w (radialPart e a b) (deform u (xy p)) ∧
    (∫ q in ball 0 3, projectedLog a b X g p q) =
      signedField u (closedRegion (3/2)) w (flatPart a b) (deform u (xy p)) := by
  have hs := measurableSet_closedRegion (3/2)
  have hsub : closedRegion (3/2) ⊆ xy '' ball 0 3 := by
    rw [xy_ball _ (by norm_num)]
    intro x hx'
    change x.1^2+x.2^2 ≤ (3/2:ℝ)^2 at hx'
    change x.1^2+x.2^2 < (3:ℝ)^2
    linarith
  have hp' : xy p ∈ closedRegion 3 := by
    have hmem : xy p ∈ xy '' ball 0 3 := mem_image_of_mem _ hp
    rw [xy_ball _ (by norm_num)] at hmem
    exact le_of_lt (show (xy p).1^2+(xy p).2^2 < (3:ℝ)^2 from hmem)
  have hX (q : Plane) : xy (X q) = deform u (xy q) := by rw [hx,xy.apply_symm_apply]
  have per {U : XY → Scalar} {C : ℝ} (hU : SampleBound u (closedRegion (3/2)) U C) :
      (∫ q in ball 0 3, g q * U (xy (X q)) ((X p-X q) 0) ((X p-X q) 1)) =
        signedField u (closedRegion (3/2)) w U (deform u (xy p)) := by
    let f := fun q => w q * sample (deform u) U q (deform u (xy p))
    have eq : (∫ q in xy '' ball 0 3, (closedRegion (3/2)).indicator f q) =
        ∫ q in closedRegion (3/2), f q := by
      rw [setIntegral_indicator hs,inter_eq_self_of_subset_right hsub]
    rw [(sample_integral h hs hw hW hb hU _ hp').2,← eq,xy_integral]
    apply setIntegral_congr_fun measurableSet_ball
    intro q _
    change g q * sample id U (xy (X q)) (xy (X p)) = (closedRegion (3/2)).indicator f (xy q)
    rw [hg,hX,hX]
    by_cases hq : xy q ∈ closedRegion (3/2)
    · rw [indicator_of_mem hq,indicator_of_mem hq]
      rfl
    · rw [indicator_of_notMem hq,indicator_of_notMem hq,zero_mul]
  refine ⟨per (h.ring_sample he he' hu),?_⟩
  simp only [projectedLog,project_log]
  exact per (flat_sample_bound h a b)
end Dust.Spectral
#print axioms Dust.Spectral.weak_integral
