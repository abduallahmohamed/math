import Ring.Matching
noncomputable section
open MeasureTheory Metric Set Dust.Force
namespace Dust.Finite

variable {R W m ε a b : ℝ} {w : Plane → ℝ} {X : Plane → Plane} {p : Plane}

def finiteAtLabel (R : ℝ) (X : Plane → Plane) (w : Plane → ℝ) (U : XY → Scalar) (p : Plane) :=
  Integrable (fun i : xy '' ball 0 R =>
    sample (fun q : xy '' ball 0 R => (xy ∘ X ∘ xy.symm) q) U i (xy (X p)))
    (labelMass (xy '' ball 0 R) (w ∘ xy.symm))

theorem finite_transport (hw : Measurable w) (hp : ∀ q ∈ ball 0 R, 0 ≤ w q)
    (U : XY → Scalar)
    (h : IntegrableOn (fun q => w q * U (xy (X q)) ((X p-X q) 0) ((X p-X q) 1))
      (ball 0 R)) : finiteAtLabel R X w U p := by
  let s := xy '' ball 0 R
  have hs : MeasurableSet s :=
    xy.toHomeomorph.measurableEmbedding.measurableSet_image' measurableSet_ball
  let g := fun i : XY => w (xy.symm i) * sample (xy ∘ X ∘ xy.symm) U i (xy (X p))
  have hi : IntegrableOn g s := by
    rw [← xy_volume.integrableOn_comp_preimage xy.toHomeomorph.measurableEmbedding]
    simp only [s,preimage_image_eq _ xy.injective,g,Function.comp_def,sample,
      ContinuousLinearEquiv.symm_apply_apply]
    exact h
  unfold finiteAtLabel labelMass
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply ((integrableOn_iff_comap_subtypeVal hs).mp hi).congr
  filter_upwards with i
  have hn : 0 ≤ w (xy.symm i) := hp _ (by
    obtain ⟨q,hq,heq⟩ := i.property
    rwa [← heq, ContinuousLinearEquiv.symm_apply_apply])
  simp only [smul_eq_mul, Function.comp_apply,ENNReal.toReal_ofReal hn,g]
  rfl

theorem finite_both (hx : Measurable X) (hw : Measurable w)
    (hn : ∀ q ∈ ball 0 R, 0 ≤ w q) (hε : 0 < ε)
    (hu : a^2 + b^2 ≤ 1) (hm : 0 < m) (hW : 0 ≤ W)
    (hwb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W)
    (hr : ∀ q ∈ ball 0 R, 1/2 ≤ 1 + ε * X q 0)
    (hs : ∀ i ∈ ball 0 R, ∀ j ∈ ball 0 R, m * ‖i-j‖ ≤ ‖X i - X j‖)
    (hp : p ∈ ball 0 R) :
    finiteAtLabel R X w (radialPart ε a b) p ∧
    finiteAtLabel R X w (fun _ x z => a * flatX x z + b * flatZ x z) p := by
  constructor
  · exact finite_transport hw hn _ ((field_bound hx hw hε hu hm hW hwb hr hs).1 p hp).1
  apply finite_transport hw hn
  have hi := (dominated_force (logKernel_measurable hw hx) (C := W/m) (by positivity)
    (fun x hx' y hy hne => log_bound (hwb y hy) hm (hs x hx' y hy) hne) hp).1
  apply ((project a b).integrable_comp hi).congr
  filter_upwards with q
  simp only [project_log,flatX,flatZ,← mul_div_assoc,← add_div]

end Dust.Finite
#print axioms Dust.Finite.finite_both
