import Ring.ShapeWitness
noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ContDiff
namespace Dust.Spectral
variable {a s b : ℝ} {f g : XY → ℝ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

lemma labelDir_product (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : XY) :
    labelDir v (fun p => f p * g p) =
      fun p => f p * labelDir v g p + g p * labelDir v f p := by
  funext p
  unfold labelDir
  rw [fderiv_fun_mul (hf p) (hg p)]
  rfl

lemma labelDir_twice_product (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (v p : XY) :
    labelDir v (labelDir v (fun q => g q * f q)) p =
    g p * labelDir v (labelDir v f) p +
    f p * labelDir v (labelDir v g) p + 2 * labelDir v g p * labelDir v f p := by
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have df' := (labelDir_diff (n:=1) v hf).differentiable (by norm_num)
  have dg' := (labelDir_diff (n:=1) v hg).differentiable (by norm_num)
  rw [labelDir_product dg df]
  change fderiv ℝ _ p v = _
  rw [fderiv_fun_add ((dg p).fun_mul (df' p)) ((df p).fun_mul (dg' p))]
  change labelDir v (fun q => g q * labelDir v f q) p +
    labelDir v (fun q => f q * labelDir v g q) p = _
  rw [labelDir_product dg df',labelDir_product df dg']
  ring

lemma labelLap_product (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : XY) :
    labelLap (fun q => g q * f q) p - g p * labelLap f p =
      labelLap g p * f p + (2 * labelDir (1,0) g p) * labelDir (1,0) f p +
        (2 * labelDir (0,1) g p) * labelDir (0,1) f p := by
  unfold labelLap
  rw [labelDir_twice_product hf hg,labelDir_twice_product hf hg]
  ring

private lemma disk_mul_plane (ha : 1 < a) {hs : 1 < s} (hl : a ≤ s)
    (hg : ContDiff ℝ ∞ g) (hf : PlaneValue hs f) :
    ∃ u : DiskH ha, ∀ p ∈ closedRegion 2, diskValue ha u p = g p * f p := by
  obtain ⟨v,hv⟩ := smooth_disk ha hg
  obtain ⟨w,_,hw⟩ := shift_scalar_orders ha hs 0 (by simpa using hl) hf
  refine ⟨diskMul ha v (w 0),fun p hp => ?_⟩
  rw [diskMul_apply ha _ _ p hp,hv p hp,hw 0 p hp,add_zero]

lemma labelLap_comm_disk (ha : 1 < a) {hs : 1 < s} (hl : a+1 ≤ s) (hd : 3 < s)
    (hg : ContDiff ℝ ∞ g) (hf : PlaneValue hs f) :
    ∃ u : DiskH ha, ∀ p ∈ closedRegion 2, diskValue ha u p =
      labelLap (fun q => g q * f q) p - g p * labelLap f p := by
  have hf' : ContDiff ℝ 2 f := by simpa using hf.finite 2 (by push_cast; linarith)
  have h₁ (v : XY) : ContDiff ℝ ∞ (labelDir v g) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have h₂ (v : XY) : ContDiff ℝ ∞ (labelDir v (labelDir v g)) :=
    ((h₁ v).fderiv_right (by simp)).clm_apply contDiff_const
  have hΔ : ContDiff ℝ ∞ (labelLap g) := (h₂ _).add (h₂ _)
  obtain ⟨x,hx⟩ := plane_realize hf
  have ht : 1 < s-1 := by linarith
  have hdir (i : Fin 2) := (hx.label_dir ht (hf'.differentiable (by norm_num)) i).plane
  have h0 := hdir 0
  have h1 := hdir 1
  rw [xy_axes.1] at h0
  rw [xy_axes.2] at h1
  obtain ⟨u,hu⟩ := disk_mul_plane ha (by linarith) hΔ hf
  obtain ⟨v,hv⟩ := disk_mul_plane ha (by linarith)
    ((contDiff_const (c := (2:ℝ))).mul (h₁ (1,0))) h0
  obtain ⟨w,hw⟩ := disk_mul_plane ha (by linarith)
    ((contDiff_const (c := (2:ℝ))).mul (h₁ (0,1))) h1
  refine ⟨u+v+w, fun p hp => ?_⟩
  rw [labelLap_product hf' (hg.of_le (by simp))]
  have hadd (y z : DiskH ha) : diskValue ha (y+z) p = diskValue ha y p + diskValue ha z p := by
    simp [diskValue]
  rw [hadd,hadd,hu p hp,hv p hp,hw p hp]

/-- The second derivatives of F cancel, leaving a disk vector one order
more regular than the individual terms in the commutator. -/
theorem labelPair_comm_disk (ha : 1 < a) {hs : 1 < s} (hl : a+1 ≤ s) (hd : 3 < s)
    (hg : ContDiff ℝ ∞ g) {F : XY → XY} (hf : PlanePair hs F) :
    ∃ V : DiskVector ha, EqOn
      (fun p => labelPair 1 (fun q => g q • F q) p - g p • labelPair 1 F p)
      (vectorValue ha V) (closedRegion 2) := by
  obtain ⟨u,hu⟩ := labelLap_comm_disk ha hl hd hg hf.1
  obtain ⟨v,hv⟩ := labelLap_comm_disk ha hl hd hg hf.2
  exact ⟨(u,v), fun p hp => Prod.ext (hu p hp).symm (hv p hp).symm⟩

theorem speed_lap (hb : 3 < b) {F : XY → XY}
    (hf : PlanePair (show 1 < b+2 by linarith) F) :
    let ha : 1 < b+1 := by linarith
    ∃ V : DiskVector ha, EqOn
      (fun p => labelPair 1 (fun q => speedSq q • F q) p - speedSq p • labelPair 1 F p)
      (vectorValue ha V) (closedRegion 2) := by
  intro ha
  exact labelPair_comm_disk ha (by linarith) (by linarith) speed_smooth hf

end Dust.Spectral
