import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The zero-thickness force on the label disk

Partial formalization of the force estimate in `ring-proof/ring.tex`.
* `dominated_force` and `dominated_force_L2` integrate the singular majorant.
* `log_gradient` identifies the actual limiting gradient off the diagonal.
* `log_force_directional` gives convergence of the integrated squared error
  to zero for difference quotients along arbitrary Lipschitz displacements.

This is first-order directional differentiation in L². Uniform Fréchet
remainders, higher derivatives, positive-thickness kernels and Sobolev
regularity recovery are separate steps.
-/

noncomputable section
open MeasureTheory Metric Set Filter
namespace Dust.Force

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The kernel controlling the force and its variations (off the diagonal). -/
def envelope (z : Plane) : ℝ := 1 + ‖z‖⁻¹

theorem envelope_nonneg (z : Plane) : 0 ≤ envelope z :=
  add_nonneg zero_le_one (inv_nonneg.mpr (norm_nonneg _))

/-- The factor of radius in polar coordinates cancels the singularity. -/
theorem envelope_integrable (R : ℝ) :
    IntegrableOn envelope (ball 0 R) := by
  have hi : IntegrableOn (fun z : Plane => ‖z‖⁻¹) (ball 0 R) := by
    apply (integrableOn_fun_norm_addHaar volume (f := fun r : ℝ ↦ r⁻¹)).mpr
    refine (integrableOn_const (C := (1 : ℝ)) (measure_Ioo_lt_top.ne)).congr_fun ?_
      measurableSet_Ioo
    intro r hr
    simp [Plane, smul_eq_mul, hr.1.ne']
  exact (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add hi

/-- One constant for every point of the label disk, even near its boundary. -/
def budget (R : ℝ) : ℝ := ∫ z in ball (0 : Plane) (R+R), envelope z

theorem translated_envelope {a : Plane} {R : ℝ} (ha : a ∈ ball 0 R) :
    IntegrableOn (fun b => envelope (a-b)) (ball 0 R) ∧
    (∫ b in ball (0 : Plane) R, envelope (a-b)) ≤ budget R := by
  have he : MeasurableEmbedding (fun b => a - b) :=
    (Homeomorph.subLeft a).measurableEmbedding
  have hp := (volume : Measure Plane).measurePreserving_sub_left a
  have hs : ball (0 : Plane) R ⊆ (fun b => a - b) ⁻¹' ball 0 (R+R) := by
    intro b hb
    exact mem_ball_zero_iff.mpr ((norm_sub_le a b).trans_lt
      (add_lt_add (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hb)))
  have hi := (hp.integrableOn_comp_preimage he).mpr (envelope_integrable (R+R))
  refine ⟨hi.mono_set hs, ?_⟩
  unfold budget
  rw [← hp.setIntegral_preimage_emb he envelope]
  exact setIntegral_mono_set hi (Eventually.of_forall fun b => envelope_nonneg (a-b))
    (Eventually.of_forall fun _ h => hs h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R C : ℝ} {K : Plane → Plane → E}

/-- A field estimate for any dominated force, variation or Taylor remainder.
The values of the integrand on the diagonal are immaterial. -/
theorem dominated_force (hK : StronglyMeasurable (Function.uncurry K))
    (hC : 0 ≤ C)
    (hd : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, b ≠ a → ‖K a b‖ ≤ C * envelope (a-b))
    {a : Plane} (ha : a ∈ ball 0 R) :
    IntegrableOn (K a) (ball 0 R) ∧
    ‖∫ b in ball (0 : Plane) R, K a b‖ ≤ C * budget R := by
  obtain ⟨hi, hb⟩ := translated_envelope ha
  have he : ∀ᵐ b ∂volume.restrict (ball (0 : Plane) R),
      ‖K a b‖ ≤ C * envelope (a-b) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ a] with b hb hne
    exact hd a ha b hb hne
  have hm : StronglyMeasurable (K a) :=
    hK.comp_measurable (measurable_const.prodMk measurable_id)
  have hd' := (show Integrable _ _ from hi).const_mul C
  refine ⟨hd'.mono' hm.aestronglyMeasurable he, ?_⟩
  exact (norm_integral_le_of_norm_le hd' he).trans
    ((integral_const_mul C _).le.trans (mul_le_mul_of_nonneg_left hb hC))

theorem dominated_force_L2 (hK : StronglyMeasurable (Function.uncurry K))
    (hC : 0 ≤ C)
    (hd : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, b ≠ a → ‖K a b‖ ≤ C * envelope (a-b)) :
    MemLp (fun a => ∫ b in ball (0 : Plane) R, K a b) 2
      (volume.restrict (ball (0 : Plane) R)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : Plane) R)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  exact MemLp.of_bound hK.integral_prod_right.aestronglyMeasurable (C * budget R)
    (ae_restrict_of_forall_mem measurableSet_ball fun _ ha => (dominated_force hK hC hd ha).2)

open EuclideanGeometry
open scoped Topology

/-- Weighted logarithmic force on the moving disk, with value zero at coincidences. -/
def logKernel (w : Plane → ℝ) (X : Plane → Plane) (a b : Plane) : Plane :=
  w b • inversion 0 1 (X a - X b)

def logVariation (w : Plane → ℝ) (X V : Plane → Plane) (a b : Plane) : Plane :=
  w b • fderiv ℝ (inversion (0 : Plane) 1) (X a - X b) (V a - V b)

variable {w : Plane → ℝ} {X V : Plane → Plane} {W L m : ℝ}

theorem logKernel_measurable (hw : Measurable w) (hx : Measurable X) :
    StronglyMeasurable (Function.uncurry (logKernel w X)) := by
  have hm : Measurable (inversion (0 : Plane) 1) := by
    unfold inversion
    simp only [vsub_eq_sub, vadd_eq_add]
    fun_prop
  exact ((hw.comp measurable_snd).smul
    (hm.comp ((hx.comp measurable_fst).sub (hx.comp measurable_snd)))).stronglyMeasurable

theorem logVariation_measurable (hw : Measurable w) (hx : Measurable X) (hv : Measurable V) :
    StronglyMeasurable (Function.uncurry (logVariation w X V)) := by
  have hm : Measurable (fun p : (Plane →L[ℝ] Plane) × Plane => p.1 p.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable
  exact ((hw.comp measurable_snd).smul
    (hm.comp (((measurable_fderiv ℝ (inversion (0 : Plane) 1)).comp
      ((hx.comp measurable_fst).sub (hx.comp measurable_snd))).prodMk
        ((hv.comp measurable_fst).sub (hv.comp measurable_snd))))).stronglyMeasurable

theorem log_bound {a b : Plane} (hw : ‖w b‖ ≤ W) (hm : 0 < m)
    (hx : m * ‖a-b‖ ≤ ‖X a - X b‖) (hne : b ≠ a) :
    ‖logKernel w X a b‖ ≤ W / m * envelope (a-b) := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hW := (norm_nonneg _).trans hw
  rw [logKernel, norm_smul, ← dist_zero_right (inversion _ _ _),
    dist_inversion_center, dist_zero_right, one_pow]
  calc
    _ ≤ W * (1 / (m * ‖a-b‖)) := mul_le_mul hw
      (one_div_le_one_div_of_le (mul_pos hm hd) hx) (by positivity) hW
    _ = W / m * ‖a-b‖⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem variation_bound {a b : Plane} (hw : ‖w b‖ ≤ W) (hm : 0 < m)
    (hx : m * ‖a-b‖ ≤ ‖X a - X b‖) (hv : ‖V a - V b‖ ≤ L * ‖a-b‖)
    (hL : 0 ≤ L) (hne : b ≠ a) :
    ‖logVariation w X V a b‖ ≤ W * L / m^2 * envelope (a-b) := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hW := (norm_nonneg _).trans hw
  rw [logVariation, fderiv_inversion, norm_smul, smul_apply, norm_smul, dist_zero_right,
    Real.norm_eq_abs ((1 / ‖X a - X b‖) ^ 2), abs_of_nonneg (sq_nonneg (1 / ‖X a - X b‖))]
  simp only [LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.norm_map]
  calc
    _ ≤ W * ((1 / (m * ‖a-b‖)) ^ 2 * (L * ‖a-b‖)) := by
      gcongr
    _ = W * L / m^2 * ‖a-b‖⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

/-- At zero thickness the integral admits a first variation at every label.
Uniform lower stretch of the deformation and a uniform Lipschitz bound on
its velocity control the apparent second-order pole of the differentiated
integrand. Both the force and its derivative field belong to local L².
Differentiation here is in the real parameter at each fixed label. -/
theorem log_force_deriv {Y U : ℝ → Plane → Plane} {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀) (hw : Measurable w) (hW : 0 ≤ W)
    (hwb : ∀ b ∈ ball 0 R, ‖w b‖ ≤ W)
    (hy : ∀ t ∈ s, Measurable (Y t)) (hu : Measurable (U t₀))
    (hm : 0 < m) (hL : 0 ≤ L)
    (hsep : ∀ t ∈ s, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, m * ‖a-b‖ ≤ ‖Y t a - Y t b‖)
    (hvel : ∀ t ∈ s, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, ‖U t a - U t b‖ ≤ L * ‖a-b‖)
    (hd : ∀ a ∈ ball 0 R, ∀ t ∈ s, HasDerivAt (fun τ => Y τ a) (U t a) t) :
    MemLp (fun a => ∫ b in ball 0 R, logKernel w (Y t₀) a b) 2
      (volume.restrict (ball (0 : Plane) R)) ∧
    MemLp (fun a => ∫ b in ball 0 R, logVariation w (Y t₀) (U t₀) a b) 2
      (volume.restrict (ball (0 : Plane) R)) ∧
    ∀ a ∈ ball 0 R, HasDerivAt (fun t => ∫ b in ball 0 R, logKernel w (Y t) a b)
      (∫ b in ball 0 R, logVariation w (Y t₀) (U t₀) a b) t₀ := by
  have ht₀ := mem_of_mem_nhds hs
  have hK := logKernel_measurable hw (hy _ ht₀)
  have hV := logVariation_measurable hw (hy _ ht₀) hu
  have hk : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, b ≠ a →
      ‖logKernel w (Y t₀) a b‖ ≤ W / m * envelope (a-b) :=
    fun a ha b hb => log_bound (hwb b hb) hm (hsep _ ht₀ a ha b hb)
  have hv : ∀ t ∈ s, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, b ≠ a →
      ‖logVariation w (Y t) (U t) a b‖ ≤ W * L / m^2 * envelope (a-b) :=
    fun t ht a ha b hb =>
      variation_bound (hwb b hb) hm (hsep t ht a ha b hb) (hvel t ht a ha b hb) hL
  refine ⟨dominated_force_L2 hK (by positivity) hk,
    dominated_force_L2 hV (by positivity) (hv _ ht₀), ?_⟩
  intro a ha
  have hi := (dominated_force hK (by positivity) hk ha).1
  have hiv := (dominated_force hV (by positivity) (hv _ ht₀) ha).1
  have hi' := (show Integrable _ _ from (translated_envelope ha).1).const_mul (W * L / m^2)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t b => logKernel w (Y t) a b)
    (F' := fun t b => logVariation w (Y t) (U t) a b)
    hs ?_ hi hiv.aestronglyMeasurable ?_ hi' ?_).2
  · filter_upwards [hs] with t ht
    exact ((logKernel_measurable hw (hy t ht)).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ a] with b hb hne
    exact fun t ht => hv t ht a ha b hb hne
  · filter_upwards [ae_restrict_mem measurableSet_ball, Measure.ae_ne _ a] with b hb hne
    intro t ht
    have hn : Y t a - Y t b ≠ 0 := norm_pos_iff.mp
      ((mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).trans_le
        (hsep t ht a ha b hb))
    have hf := (hasFDerivAt_inversion (R := 1) hn).differentiableAt.hasFDerivAt
    exact (hf.comp_hasDerivAt t ((hd a ha t ht).sub (hd b hb t ht))).const_smul (w b)

/-- Upgrade a pointwise parameter derivative, uniformly bounded on a
neighbourhood, to mean-square convergence of the difference quotients. -/
theorem derivative_in_mean_square {F G : ℝ → Plane → E} {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hf : ∀ t ∈ s, StronglyMeasurable (F t)) (hg : StronglyMeasurable (G t₀))
    (hd : ∀ t ∈ s, ∀ a ∈ ball 0 R, HasDerivAt (fun τ => F τ a) (G t a) t)
    (hb : ∀ t ∈ s, ∀ a ∈ ball 0 R, ‖G t a‖ ≤ C) :
    Tendsto (fun t => ∫ a in ball (0 : Plane) R,
      ‖slope (fun τ => F τ a) t₀ t - G t₀ a‖ ^ 2) (𝓝[≠] t₀) (𝓝 0) := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have ht₀ := mem_of_mem_nhds hs
  have hr' : ∀ᶠ t in 𝓝[≠] t₀, t ∈ ball t₀ r :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hr)
  have hnb : ∀ᶠ t in 𝓝[≠] t₀, t ≠ t₀ := self_mem_nhdsWithin
  have hi : IntegrableOn (fun _ : Plane => (C+C)^2) (ball 0 R) :=
    integrableOn_const measure_ball_lt_top.ne
  rw [← integral_zero (μ := volume.restrict (ball (0 : Plane) R)) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C+C)^2) _ _ hi
  · filter_upwards [ae_restrict_mem measurableSet_ball] with a ha
    simpa using (((hd _ ht₀ a ha).tendsto_slope.sub
      (tendsto_const_nhds (x := G t₀ a))).norm.pow 2)
  · filter_upwards [hr'] with t ht
    simp only [slope_def_module]
    exact (((((hf t (hrs ht)).sub (hf t₀ ht₀)).const_smul ((t-t₀)⁻¹)).sub hg).norm.pow
      2).aestronglyMeasurable
  · filter_upwards [hr', hnb] with t ht hne
    filter_upwards [ae_restrict_mem measurableSet_ball] with a ha
    have hdiff := (convex_ball t₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => F τ a) (f' := fun τ => G τ a)
      (fun τ hτ => (hd τ (hrs hτ) a ha).hasDerivWithinAt)
      (fun τ hτ => hb τ (hrs hτ) a ha) (mem_ball_self hr) ht
    have hslope : ‖slope (fun τ => F τ a) t₀ t‖ ≤ C := by
      rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀
        (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), mul_comm]
      exact hdiff
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add hslope (hb t₀ ht₀ a ha))) 2

/-- First variation in L² of the weighted force for K₀(x,y) = log ‖x-y‖.
The neighbourhood is open so the same uniform controls apply to every
nearby parameter. No derivative estimate on the diagonal is assumed. -/
theorem log_force_deriv_L2 {Y U : ℝ → Plane → Plane} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (ht₀ : t₀ ∈ s) (hw : Measurable w) (hW : 0 ≤ W)
    (hwb : ∀ b ∈ ball 0 R, ‖w b‖ ≤ W)
    (hy : ∀ t ∈ s, Measurable (Y t)) (hu : ∀ t ∈ s, Measurable (U t))
    (hm : 0 < m) (hL : 0 ≤ L)
    (hsep : ∀ t ∈ s, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, m * ‖a-b‖ ≤ ‖Y t a - Y t b‖)
    (hvel : ∀ t ∈ s, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, ‖U t a - U t b‖ ≤ L * ‖a-b‖)
    (hd : ∀ a ∈ ball 0 R, ∀ t ∈ s, HasDerivAt (fun τ => Y τ a) (U t a) t) :
    Tendsto (fun t => ∫ a in ball (0 : Plane) R,
      ‖slope (fun τ => ∫ b in ball 0 R, logKernel w (Y τ) a b) t₀ t -
        ∫ b in ball 0 R, logVariation w (Y t₀) (U t₀) a b‖ ^ 2) (𝓝[≠] t₀) (𝓝 0) := by
  refine derivative_in_mean_square
    (F := fun t a => ∫ b in ball 0 R, logKernel w (Y t) a b)
    (G := fun t a => ∫ b in ball 0 R, logVariation w (Y t) (U t) a b)
    (C := W * L / m^2 * budget R) (hs.mem_nhds ht₀)
    (fun t ht => (logKernel_measurable hw (hy t ht)).integral_prod_right)
    (logVariation_measurable hw (hy t₀ ht₀) (hu t₀ ht₀)).integral_prod_right ?_ ?_
  · exact fun t ht => (log_force_deriv (hs.mem_nhds ht) hw hW hwb hy (hu t ht)
      hm hL hsep hvel hd).2.2
  · intro t ht a ha
    exact (dominated_force (logVariation_measurable hw (hy t ht) (hu t ht))
      (C := W * L / m^2) (by positivity)
      (fun x hx b hb => variation_bound (hwb b hb) hm (hsep t ht x hx b hb)
        (hvel t ht x hx b hb) hL) ha).2

/-- In particular each Lipschitz displacement gives a genuine L² directional
derivative of the log force at a configuration with positive lower stretch.
The constant L can be any strictly positive Lipschitz upper bound. -/
theorem log_force_directional {X V : Plane → Plane}
    (hw : Measurable w) (hW : 0 ≤ W) (hwb : ∀ b ∈ ball 0 R, ‖w b‖ ≤ W)
    (hx : Measurable X) (hv : Measurable V) (hm : 0 < m) (hL : 0 < L)
    (hsep : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, m * ‖a-b‖ ≤ ‖X a - X b‖)
    (hvel : ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R, ‖V a - V b‖ ≤ L * ‖a-b‖) :
    Tendsto (fun t => ∫ a in ball (0 : Plane) R,
      ‖slope (fun τ : ℝ => ∫ b in ball 0 R, logKernel w (fun u => X u + τ • V u) a b) 0 t -
        ∫ b in ball 0 R, logVariation w X V a b‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  let Y : ℝ → Plane → Plane := fun t a => X a + t • V a
  let s := ball (0 : ℝ) (m / 2 / L)
  have hs : (0 : ℝ) ∈ s := mem_ball_self (by positivity)
  have hsep' : ∀ t ∈ s, ∀ a ∈ ball 0 R, ∀ b ∈ ball 0 R,
      m / 2 * ‖a-b‖ ≤ ‖Y t a - Y t b‖ := by
    intro t ht a ha b hb
    have ht' := (lt_div_iff₀ hL).mp (mem_ball_zero_iff.mp ht)
    have hdiff : ‖t • (V a - V b)‖ ≤ m / 2 * ‖a-b‖ := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hvel a ha b hb) (norm_nonneg _)).trans
        ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)))
    have hbound : m / 2 * ‖a-b‖ + ‖t • (V a - V b)‖ ≤ ‖X a - X b‖ := by
      refine (add_le_add le_rfl hdiff).trans ?_
      rw [← add_mul, add_halves]
      exact hsep a ha b hb
    have h1 := norm_sub_norm_le (X a - X b) (-(t • (V a - V b)))
    rw [norm_neg, sub_neg_eq_add] at h1
    unfold Y
    rw [add_sub_add_comm, ← smul_sub]
    exact (le_sub_iff_add_le.mpr hbound).trans h1
  have hd : ∀ a ∈ ball 0 R, ∀ t ∈ s, HasDerivAt (fun τ => Y τ a) (V a) t := by
    intro a _ t _
    simpa [Y] using ((hasDerivAt_id' t).smul_const (V a)).const_add (X a)
  have h := log_force_deriv_L2 (Y := Y) (U := fun _ => V) isOpen_ball hs hw hW hwb
    (fun t _ => hx.add (hv.const_smul t)) (fun _ _ => hv) (half_pos hm) hL.le
    hsep' (fun _ _ => hvel) hd
  have hy : Y 0 = X := by funext a; simp [Y]
  rw [hy] at h
  exact h

/-- The inversion used above really is the gradient of the limiting potential. -/
theorem log_gradient {z : Plane} (hz : z ≠ 0) :
    HasGradientAt (fun x : Plane => Real.log ‖x‖) (inversion 0 1 z) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).const_smul ((2:ℝ)⁻¹)
  have he : (fun x : Plane => Real.log ‖x‖) =
      fun x : Plane => (2:ℝ)⁻¹ • Real.log (‖x‖ ^ 2) := by
    funext x
    simp [Real.log_pow, smul_eq_mul]
  rw [he, hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  simp [inversion, InnerProductSpace.toDual_apply_apply,
    two_smul, smul_eq_mul]
  ring

end Dust.Force

#print axioms Dust.Force.log_force_directional
#print axioms Dust.Force.log_gradient
