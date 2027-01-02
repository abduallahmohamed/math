import Ring.MatterTube
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000

def verticalFlip (p : XY) : XY := (p.1,-p.2)

lemma flip_dist (x y : XY) : dist (verticalFlip x) (verticalFlip y) = dist x y := by
  simp [Prod.dist_eq,verticalFlip]

def reflectAverage (W : XY → XY) (x : XY) :=
  (1/2 : ℝ) • (W x + verticalFlip (W (verticalFlip x)))

theorem symmetric_baseline {W : XY → XY} (hw : BaselineChart W)
    (he : ∀ x ∈ closedRegion 2, W (verticalFlip x) = verticalFlip (W x)) :
    BaselineChart (reflectAverage W) ∧ EqOn (reflectAverage W) W (closedRegion 2) ∧
      ∀ x, reflectAverage W (verticalFlip x) = verticalFlip (reflectAverage W x) := by
  have hd : ContDiff ℝ ∞ verticalFlip := contDiff_fst.prodMk contDiff_snd.neg
  have hs : ContDiff ℝ ∞ (reflectAverage W) :=
    (contDiff_const (c:=(1/2:ℝ))).smul (hw.smooth.add (hd.comp (hw.smooth.comp hd)))
  have hf : Function.Involutive verticalFlip := by intro x; simp [verticalFlip]
  have hr (x : XY) : rad (verticalFlip x) = rad x := by simp [rad,verticalFlip]
  have ho (x : XY) (hx : 3 < rad x) : reflectAverage W x = 0 := by
    simp [reflectAverage,hw.outside x hx,hw.outside _ (show 3 < rad (verticalFlip x) by rwa [hr]),
      show verticalFlip 0 = 0 by simp [verticalFlip]]
  have hL := hw.small.toSmallChange.lip
  have hLip : LipschitzWith (1/2) (reflectAverage W) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [reflectAverage,reflectAverage,dist_eq_norm,← smul_sub,norm_smul,
      add_sub_add_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
    rw [← dist_eq_norm,← dist_eq_norm,flip_dist]
    have h₁ := hL.dist_le_mul x y
    have h₂ := hL.dist_le_mul (verticalFlip x) (verticalFlip y)
    rw [flip_dist] at h₂
    norm_num at h₁ h₂ ⊢
    linarith
  refine ⟨make_baseline hs (arc_compact ho) ho ?_,?_,?_⟩
  · intro x
    refine ⟨?_,by simpa using norm_fderiv_le_of_lipschitz (𝕜:=ℝ) (x₀:=x) hLip⟩
    by_cases hx : 3 < rad x
    · rw [ho x hx,norm_zero]; norm_num
    have h₁ := hw.small.displacement x ((arc_disk (by norm_num)).mpr (le_of_not_gt hx))
    have h₂ := hw.small.displacement (verticalFlip x) ((arc_disk (by norm_num)).mpr (by
      rw [hr]; exact le_of_not_gt hx))
    rw [reflectAverage,norm_smul]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
    have hv (v : XY) : ‖verticalFlip v‖ = ‖v‖ := by simp [verticalFlip,Prod.norm_def]
    rw [hv]
    norm_num
    linarith
  · intro x hx
    rw [reflectAverage,he x hx,hf]
    ext <;> simp <;> ring
  · intro x
    rw [reflectAverage,reflectAverage,hf]
    ext <;> simp [verticalFlip]; ring
end Dust.Spectral
