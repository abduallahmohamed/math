import Ring.ClockBound
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

variable {U : Metric}

def AxialMetric (U : Metric) : Prop :=
  ∀ θ x v w, pairing (U (spin θ x)) (liftSpin θ v) (liftSpin θ w) = pairing (U x) v w

lemma spin_flat (θ : ℝ) (v w : Vec) :
    pairing RelMotion.flat (liftSpin θ v) (liftSpin θ w) = pairing RelMotion.flat v w := by
  simp [flat_eq,Dust.flat,pairing,Index,Fin.sum_univ_four,liftSpin,spacePart,spin,rotation,xy]
  linear_combination (v 1 * w 1 + v 2 * w 2) * cos_sq_add_sin_sq θ

lemma trial_axial (ha : AxialMetric U) (δ : ℝ) : AxialMetric (trialMetric δ U) := by
  have h (x : Space) (v w : Vec) : pairing (trialMetric δ U x) v w =
      pairing RelMotion.flat v w + δ^2 * pairing (U x) v w := by
    unfold trialMetric RelMotion.perturbed
    simp only [pairing,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  intro θ x v w
  rw [h,h,spin_flat,ha θ x v w]

theorem bounded_trial (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (ht : 0 < t)
    (hw : BaselineChart W) (hf : ∀ p, W (verticalFlip p) = verticalFlip (W p))
    (hu : ∀ i j, ContDiff ℝ ∞ (fun x => U x i j))
    (hs : ∀ x i j, U x i j = U x j i) (ha : AxialMetric U)
    {M N : ℝ} (hm : ∀ x i j, |U x i j| ≤ M)
    (hn : ∀ a ∈ closedRegion 2, (sectionVelocity W a).1^2 + (sectionVelocity W a).2^2 ≤ N)
    (hb : δ^2 * M ≤ 1/8) (hv : δ^2 * N ≤ 1/4) :
    TrialData δ ε t W U := by
  have hg (x : Space) (i j : Index) : |trialMetric δ U x i j - Dust.flat i j| ≤ 1/8 := by
    change |RelMotion.flat i j + δ^2 * U x i j - Dust.flat i j| ≤ _
    rw [flat_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg δ)]
    exact (mul_le_mul_of_nonneg_left (hm x i j) (sq_nonneg _)).trans hb
  refine ⟨hd,he,ht,hw,hf,hu,hs,hg,trial_axial ha δ,?_⟩
  intro a h
  apply clock_of_bound (hg (atMeridian ε W a))
  · apply meridian_positive hw he
    change a.1^2+a.2^2 ≤ 2^2 at h
    exact sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [mul_pow,mul_pow,← mul_add]
  exact (mul_le_mul_of_nonneg_left (hn a h) (sq_nonneg _)).trans hv
end Dust.Spectral
