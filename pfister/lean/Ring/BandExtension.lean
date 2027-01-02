import Ring.BandCoordinate

noncomputable section
open Dust.Finite Real Set Metric Filter Topology
open scoped ContDiff
namespace Dust.Spectral

def bandMask (p : XY) : ℝ :=
  smoothTransition (2*(p.1^2+p.2^2)-9) * smoothTransition (9-(p.1^2+p.2^2))

lemma bandMask_smooth : ContDiff ℝ ∞ bandMask :=
  (smoothTransition.contDiff.comp (f := fun p : XY => 2*(p.1^2+p.2^2)-9) (by fun_prop)).mul
    taper_smooth

lemma bandMask_one {p : XY} (hp : fderiv ℝ diskCutoff p ≠ 0) : bandMask p = 1 := by
  have hc : Continuous (fun q : XY => q.1^2+q.2^2) := by fun_prop
  have h₁ : 5 ≤ p.1^2+p.2^2 := by
    by_contra! h
    have he : diskCutoff =ᶠ[𝓝 p] (fun _ => (1:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact smoothTransition.one_of_one_le (by linarith)
    exact hp (by simp [he.fderiv_eq (𝕜 := ℝ)])
  have h₂ : p.1^2+p.2^2 ≤ 8 := by
    by_contra! h
    have he : diskCutoff =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with q hq
      exact smoothTransition.zero_of_nonpos (by linarith)
    exact hp (by simp [he.fderiv_eq (𝕜 := ℝ)])
  unfold bandMask
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*(p.1^2+p.2^2)-9),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 9-(p.1^2+p.2^2)),one_mul]

lemma bandMask_mul {F : XY → ℝ}
    (hF : ContDiffOn ℝ ∞ F {p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16}) :
    ContDiff ℝ ∞ (fun p => bandMask p * F p) := by
  have hc : Continuous (fun q : XY => q.1^2+q.2^2) := by fun_prop
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16
  · apply bandMask_smooth.contDiffAt.mul
    exact hF.contDiffAt (hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h.1 h.2))
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  by_cases hl : p.1^2+p.2^2 ≤ 4
  · filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (show p.1^2+p.2^2 < 9/2 by linarith))] with q hq
    simp [bandMask,smoothTransition.zero_of_nonpos (by linarith : 2*(q.1^2+q.2^2)-9 ≤ 0)]
  · have hh := le_of_not_gt (fun hh => h ⟨lt_of_not_ge hl, hh⟩)
    filter_upwards [hc.continuousAt.eventually
      (lt_mem_nhds (show 9 < p.1^2+p.2^2 by linarith))] with q hq
    simp [bandMask,smoothTransition.zero_of_nonpos (by linarith : 9-(q.1^2+q.2^2) ≤ 0)]

theorem band_extension {r : ℝ} (hr : 1 < r) {F : XY → ℝ} {u : XY → XY}
    (hu : ∀ p, fderiv ℝ diskCutoff p ≠ 0 → u p = 0)
    (hF : ContDiffOn ℝ ∞ F {p : XY | 4 < p.1^2+p.2^2 ∧ p.1^2+p.2^2 < 16}) :
    ∃ v, BandRep hr u F v := by
  let g := fun p : Plane => (↑(bandMask (xy p) * F (xy p)) : ℂ)
  have hg : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp ((bandMask_mul hF).comp xy.contDiff)
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 3)
    intro p hp
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    have h : 9 - ((xy p).1^2+(xy p).2^2) ≤ 0 := by rw [xy_norm_sq]; nlinarith
    apply hp
    simp [g,bandMask,smoothTransition.zero_of_nonpos h]
  obtain ⟨v,hv⟩ := smooth_coord hr hg hc
  refine ⟨v,fun p hp => ?_⟩
  rw [hv]
  simp [g,bandMask_one hp,deform,hu _ hp]

end Dust.Spectral
#print axioms Dust.Spectral.band_extension
