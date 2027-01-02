import Ring.SpatialLocalRep
import Ring.SpatialClassicalDerivative

noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {s : ℝ} {x : Coeff} {f : Space → ℝ}

theorem rep_diff (h : LocalRep s x f) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (i : Fin 3) :
    LocalRep (s-1) (diff s i x) (partialD i.succ f) := by
  obtain ⟨a,he,ha⟩ := h
  have hk : HasCompactSupport (partialD i.succ f) := hc.fderiv_apply ℝ _
  have hm : MemLp (partialD i.succ f) 2 (volume : Measure Space) :=
    (partial_continuous hf i).memLp_of_hasCompactSupport hk
  let b := hm.toLp _
  have hb : toCoeff b =ᵐ[volume] fun p : Domain => (partialD i.succ f p.ofLp : ℂ) := by
    refine (toCoeff_ae b).trans ?_
    have hh := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae hm.coeFn_toLp
    filter_upwards [hh] with p hp
    exact congrArg Complex.ofReal hp
  exact ⟨toCoeff b, by rw [diff_spec,he,classical_derivative hf hc i ha hb],hb⟩

theorem rep_lap (h : LocalRep s x f) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ y : Coeff, LocalRep (s-2) y (spaceLap f) ∧ represent (s-2) y = Δ (represent s x) := by
  let y := fun i : Fin 3 => diff (s-1) i (diff s i x)
  let g := fun i : Fin 3 => partialD i.succ (partialD i.succ f)
  have h2 (i : Fin 3) : ContDiff ℝ 1 (partialD i.succ f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hr (i : Fin 3) : LocalRep (s-1-1) (y i) (g i) :=
    rep_diff (rep_diff h (hf.of_le (by norm_num)) hc i) (h2 i) (hc.fderiv_apply ℝ _) i
  rw [show s-2 = s-1-1 by ring]
  refine ⟨∑ i, y i, ?_, ?_⟩
  · rw [show spaceLap f = ∑ i, g i by funext p; rw [Finset.sum_apply]; rfl]
    exact rep_sum hr
  · rw [map_sum,laplacian_eq_sum axes]
    apply Finset.sum_congr rfl
    intro i _
    unfold y
    rw [diff_spec,diff_spec]
    rfl

end Dust.Spectral.Spatial
