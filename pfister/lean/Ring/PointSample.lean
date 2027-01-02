import Ring.ShiftSample
import Ring.ForceUnique

noncomputable section
open Dust.Finite Dust.Spectral MeasureTheory Set Metric Filter Topology
open scoped NNReal
namespace Dust.Clock
variable {a : ℝ} {h : 1 < a} {u : XY → XY} {v : DiskVector h}

def encode (x : XY) : ℂ := (x.1:ℂ) - x.2 * Complex.I

theorem point_sample (hu : Continuous u) (hl : Separated u)
    (he : DiskForceEq h v u density (flatPart 1 0) (flatPart 0 1)) :
    ∀ x ∈ closedRegion 2, encode (vectorValue h v x) = ∫ y, logSample u x y := by
  obtain ⟨hi,hc⟩ := shift_sample hu hl
  have ha : (fun p => encode (vectorValue h v (Finite.xy p))) =ᵐ[volume.restrict (closedBall (0:Plane) 2)]
      (fun p => ∫ y, logSample u (Finite.xy p) y) := by
    apply (ae_restrict_iff' measurableSet_closedBall).mpr
    filter_upwards [he] with p hp
    intro hq
    have hs := (in_disk p).mpr hq
    rw [hp hs,logSample_integral _ _ (hi _ hs)]
    rfl
  have hd : closedBall (0:Plane) 2 ⊆ closure (interior (closedBall 0 2)) := by
    rw [interior_closedBall _ (by norm_num),closure_ball _ (by norm_num)]
  have hf : Continuous encode := by unfold encode; fun_prop
  have hj := hc.comp Finite.xy.continuous.continuousOn
    (show MapsTo Finite.xy (closedBall (0:Plane) 2) (closedRegion 2) from fun p => (in_disk p).mpr)
  have hh := Measure.eqOn_of_ae_eq ha (hf.comp (vector_cont h v)).continuousOn hj hd
  intro x hx
  obtain ⟨p,rfl⟩ := Finite.xy.surjective x
  exact hh ((in_disk p).mp hx)

lemma deform_gap (V : XY → XY) (t : ℝ) (x y : XY) :
    asC (deform (t • V) x) - asC (deform (t • V) y) =
      asC (x-y) - (t:ℂ)*(asC (V y)-asC (V x)) := by
  apply Complex.ext <;> simp [deform,asC] <;> ring

lemma small_separated {V : XY → XY} {K : ℝ≥0} (hz : LipschitzWith K (asC ∘ V))
    {t : ℝ} (ht : |t| * K < 1/2) : Separated (t • V) := by
  intro x y
  rw [deform_gap]
  have ha : ‖y-x‖ ≤ ‖asC (x-y)‖ := by
    rw [norm_sub_rev,Prod.norm_def]
    exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  have hb : ‖asC (V y)-asC (V x)‖ ≤ K * ‖asC (x-y)‖ :=
    (hz.norm_sub_le y x).trans (mul_le_mul_of_nonneg_left ha K.coe_nonneg)
  have hu := norm_sub_norm_le (asC (x-y)) ((t:ℂ) * (asC (V y)-asC (V x)))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hu
  linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg t),
    mul_le_mul_of_nonneg_right ht.le (norm_nonneg (asC (x-y)))]

theorem point_deriv {V : XY → XY} {K : ℝ≥0} {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2)
    (hv : Continuous V) (hz : LipschitzWith K (asC ∘ V)) {F : ℝ → DiskVector h}
    (he : ∀ᶠ t : ℝ in 𝓝 0, DiskForceEq h (F t) (t • V) density (flatPart 1 0) (flatPart 0 1)) :
    HasDerivAt (fun t => encode (vectorValue h (F t) (r,0)))
      (∫ y, modeKernel normalizedWeight (asC ∘ V) r y) 0 := by
  apply (normalizedWeight_spec.1.axis_derivative hz hr).congr_of_eventuallyEq
  have hs : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < 1/2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [hs,he] with t ht hh
  have hp : (r,0) ∈ closedRegion 2 := by
    change r^2 + (0:ℝ)^2 ≤ (2:ℝ)^2
    nlinarith [hr.1,hr.2]
  rw [point_sample (show Continuous (t • V) from continuous_const.smul hv) (small_separated hz ht) hh _ hp]
  unfold axisForce
  apply integral_congr_ae
  filter_upwards with y
  rw [logSample,deform_gap]
  rfl

end Dust.Clock
