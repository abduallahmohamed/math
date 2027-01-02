import Ring.AverageCore

noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {ε : ℝ} {Y : XY → XY}

/-- The normalized angular bump has total mass one, independently of the disk label. -/
theorem avg_window :
    ∃ χ : AvgCut, ∀ z : XY, rad z ≤ 2 → (∫ t : ℝ, χ.val (z,t)) = 1 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let m := ∫ t : ℝ, φ t
  have hm : 0 < m := by
    apply φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero φ.hasCompactSupport
      (fun _ => φ.nonneg) (x := 0)
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]
    exact one_ne_zero
  let w := fun p : XY × ℝ => diskCutoff p.1 * φ p.2 / m
  have hw : ContDiff ℝ ∞ w :=
    ((diskCutoff_smooth.comp contDiff_fst).mul (φ.contDiff.comp contDiff_snd)).div_const m
  have hk : IsCompact (tsupport diskCutoff ×ˢ tsupport ⇑φ) :=
    IsCompact.prod diskCutoff_compact φ.hasCompactSupport
  have hs : Function.support w ⊆ tsupport diskCutoff ×ˢ tsupport ⇑φ := by
    intro p hp
    exact ⟨subset_tsupport _ (show diskCutoff p.1 ≠ 0 from fun h => hp (by simp [w,h])),
      subset_tsupport _ (show φ p.2 ≠ 0 from fun h => hp (by simp [w,h]))⟩
  have hd : tsupport diskCutoff ⊆ {z | z.1 ^ 2 + z.2 ^ 2 ≤ (8:ℝ)} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    intro z hz
    change z.1 ^ 2 + z.2 ^ 2 ≤ 8
    exact le_of_not_gt fun h => hz (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hreg : tsupport w ⊆ avgRegion := by
    intro p hp
    obtain ⟨hz,ht⟩ := closure_minimal hs hk.isClosed hp
    rw [φ.tsupport_eq,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at ht
    change |p.2| ≤ 1/2 at ht
    have hz' : p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 8 := hd hz
    exact ⟨(Real.sqrt_lt' (by norm_num : (0:ℝ) < 3)).mpr (by linarith),by linarith⟩
  refine ⟨⟨w,hw,HasCompactSupport.of_support_subset_isCompact hk hs,hreg⟩,?_⟩
  intro z hz
  have hc := diskCutoff_one (p := z) (by linarith [(Real.sqrt_le_iff.mp hz).2])
  change (∫ t : ℝ, diskCutoff z * φ t / m) = 1
  simp only [hc,one_mul,integral_div]
  exact div_self hm.ne'

theorem avg_recovers (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    {χ : AvgCut} (hw : ∀ z : XY, rad z ≤ 2 → (∫ t : ℝ, χ.val (z,t)) = 1)
    {f : Space → ℝ} {g : XY → ℝ}
    (hf : ∀ p, rad (tubeLabel ε Y p) ≤ 2 → f p = g (tubeLabel ε Y p))
    (z : XY) (hz : rad z ≤ 2) : fiberAvg ε Y χ f z = g z := by
  have h (t : ℝ) : χ.val (z,t) * f (avgPoint ε Y (z,t)) = χ.val (z,t) * g z := by
    by_cases ht : χ.val (z,t) = 0
    · simp [ht]
    have hl : tubeLabel ε Y (avgPoint ε Y (z,t)) = z :=
      avgPoint_label he hy _ (χ.supp (subset_tsupport _ ht))
    rw [hf _ (by rw [hl]; exact hz),hl]
  simp only [fiberAvg,h,integral_mul_const,hw z hz,one_mul]

end Dust.Spectral.Spatial
