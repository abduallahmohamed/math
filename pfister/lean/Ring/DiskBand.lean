import Ring.CloudRep
import Ring.DiskLabels

noncomputable section
open Set Dust.Finite MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {r : ℝ} {n : ℕ} {U : XY → Scalar}

def diskBand (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (h : GoodProfile U) :=
  cloud labelVolume ((regular_profile h).lift_cont hn) ∘ diskLabels hr

theorem diskBand_rep {hr : 1 < r-1} (hn : r-1 ≤ 2*n) (h : GoodProfile U)
    {a : Pair × Coeff} {u : XY → XY} {w : XY → ℝ}
    (hx : ShapeRep hr u a.1) (hw : Represents hr a.2 w)
    (hp : (diskLabels hr a).1 ∈ positions Labels) :
    BandRep hr (trim u) (signedField (trim u) (closedRegion (3/2)) w U)
      (diskBand hr hn h a) := by
  let : IsFiniteMeasure (volume.comap (Subtype.val : Labels → XY)) := labelsFinite
  exact cloud_rep (measurableSet_closedRegion _) hw.continuous.measurable hr hn h
    (diskLabels hr a) hp (disk_shape hx) (disk_weight hw) (trim_band u)

lemma cloud_at (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (h : GoodProfile U)
    {a : Pair × Coeff} (hp : (diskLabels hr a).1 ∈ positions Labels) :
    ContDiffAt ℝ ∞ (cloud labelVolume ((regular_profile h).lift_cont hn)) (diskLabels hr a) :=
  (cloud_smooth labelVolume ((regular_profile h).lift_smooth hr hn)).contDiffAt
    ((positions_open.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)

theorem diskBand_smooth (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (h : GoodProfile U)
    {a : Pair × Coeff} (hp : (diskLabels hr a).1 ∈ positions Labels) :
    ContDiffAt ℝ ∞ (diskBand hr hn h) a :=
  (cloud_at hr hn h hp).comp a
    ((contDiff_const.add (labelLinearMap hr).contDiff).contDiffAt)

lemma diskBand_deriv (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (h : GoodProfile U)
    {a : Pair × Coeff} (hp : (diskLabels hr a).1 ∈ positions Labels) :
    fderiv ℝ (diskBand hr hn h) a =
      (fderiv ℝ (cloud labelVolume ((regular_profile h).lift_cont hn)) (diskLabels hr a)).comp
        (labelLinearMap hr) :=
  (((cloud_at hr hn h hp).differentiableAt (by simp)).hasFDerivAt.comp a
    (disk_deriv hr a)).fderiv

theorem diskBand_uniform {b c A : ℝ} (hu : b^2+c^2 ≤ 1) (hA : 0 ≤ A)
    (hr : 1 < r-1) (hn : r-1 ≤ 2*n) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ a : Pair × Coeff, ‖a.1‖ < η → ‖a.2‖ ≤ A →
      let F := diskBand hr hn (radialGood b c he)
      let G := diskBand hr hn (flatGood b c)
      ‖F a - G a‖ < δ ∧ ‖fderiv ℝ F a - fderiv ℝ G a‖ < δ := by
  obtain ⟨η,hη,hp⟩ := disk_inside hr
  refine ⟨η,hη,?_⟩
  intro δ hd
  let C := ‖labelLinearMap hr‖
  have hC : 0 ≤ C := by unfold C; positivity
  have hε : 0 < δ / (C+1) := by positivity
  have hs : δ / (C+1) * C < δ := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have hB : 0 ≤ ‖restrictReal hr‖ * A := by positivity
  filter_upwards [cloud_uniform labelVolume hu hB hr hn hε] with e he
  intro h a ha hw
  have hb : ‖(diskLabels hr a).2‖ ≤ ‖restrictReal hr‖ * A := by
    change ‖(0 : C(Labels,ℝ)) + restrictReal hr a.2‖ ≤ _
    rw [zero_add]
    exact ((restrictReal hr).le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  obtain ⟨h₁,h₂⟩ := he h _ (hp a ha) hb
  refine ⟨h₁.trans_le (div_le_self hd.le (by linarith)),?_⟩
  rw [diskBand_deriv hr hn _ (hp a ha),diskBand_deriv hr hn _ (hp a ha),
    ← ContinuousLinearMap.sub_comp]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
    ((mul_le_mul_of_nonneg_right h₂.le hC).trans_lt hs)
end Dust.Spectral
