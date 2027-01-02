import Ring.SpeedLap
noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral
variable {b : ℝ} {f g : XY → ℝ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

lemma labelDir_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : XY) :
    labelDir v (fun p => f p - g p) = fun p => labelDir v f p - labelDir v g p := by
  funext p
  unfold labelDir
  rw [fderiv_fun_sub (hf p) (hg p)]
  rfl

lemma labelLap_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : XY) :
    labelLap (fun q => f q - g q) p = labelLap f p - labelLap g p := by
  have h (v : XY) : labelDir v (labelDir v (fun q => f q - g q)) =
      fun q => labelDir v (labelDir v f) q - labelDir v (labelDir v g) q := by
    rw [labelDir_sub (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    exact labelDir_sub ((labelDir_diff (n:=1) v hf).differentiable (by norm_num))
      ((labelDir_diff (n:=1) v hg).differentiable (by norm_num)) v
  unfold labelLap
  rw [h,h]
  ring

lemma labelPair_sub {F G : XY → XY} (hf : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 G) (p : XY) :
    labelPair 1 (fun q => F q - G q) p = labelPair 1 F p - labelPair 1 G p :=
  Prod.ext (labelLap_sub hf.fst hg.fst p) (labelLap_sub hf.snd hg.snd p)

lemma labelLap_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (labelLap f) := by
  have h (v : XY) : ContDiff ℝ ∞ (labelDir v f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have h' (v : XY) : ContDiff ℝ ∞ (labelDir v (labelDir v f)) :=
    ((h v).fderiv_right (by simp)).clm_apply contDiff_const
  exact (h' _).add (h' _)

theorem speed_arc (hb : 3 < b) {F : XY → XY}
    (hf : PlanePair (show 1 < b+2 by linarith) F) :
    let ha : 1 < b+1 := by linarith
    ∃ V : DiskVector ha, EqOn
      (fun p => labelPair 1 (fun q => speedSq q • (F q - q)) p - speedSq p • labelPair 1 F p)
      (vectorValue ha V) (closedRegion 2) := by
  intro ha
  obtain ⟨V,hV⟩ := speed_lap hb hf
  have hF : ContDiff ℝ 2 F := by simpa using plane_pair_finite hf 2 (by push_cast; linarith)
  have hu : ContDiff ℝ 2 (fun q => speedSq q • F q) :=
    (speed_smooth.of_le (by simp)).smul hF
  have hg : ContDiff ℝ ∞ (fun q : XY => speedSq q • q) := speed_smooth.smul contDiff_id
  obtain ⟨x,hx⟩ := smooth_disk ha (labelLap_smooth hg.fst)
  obtain ⟨y,hy⟩ := smooth_disk ha (labelLap_smooth hg.snd)
  refine ⟨V - (x,y),fun p hp => ?_⟩
  have he : vectorValue ha (V - (x,y)) p = vectorValue ha V p -
      labelPair 1 (fun q : XY => speedSq q • q) p := by
    have hh : vectorValue ha (x,y) p = labelPair 1 (fun q : XY => speedSq q • q) p :=
      Prod.ext (hx p hp) (hy p hp)
    rw [← hh]
    simp [vectorValue,diskValue]
  simp only [smul_sub]
  rw [labelPair_sub hu (hg.of_le (by simp)),he,← hV hp]
  exact sub_right_comm _ _ _

end Dust.Spectral
