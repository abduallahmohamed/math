import Ring.LabelSmooth
import Ring.LabelIntegral

noncomputable section
open Set Dust.Finite MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
  {f : XY → Coeff}

def cloud (hf : ContinuousOn f sourceOpen) (p : C(K,XY) × C(K,ℝ)) :=
  labelIntegral μ (labelWeight p.2 (along hf p.1))

theorem cloud_smooth (hf : ContDiffOn ℝ ∞ f sourceOpen) :
    ContDiffOn ℝ ∞ (cloud μ hf.continuousOn) (positions K ×ˢ univ) := by
  have hc : ContDiffOn ℝ ∞ (fun p : C(K,XY) × C(K,ℝ) => along hf.continuousOn p.1)
      (positions K ×ˢ univ) :=
    (along_smooth hf).comp contDiffOn_fst (fun _ hp => hp.1)
  exact (labelIntegral μ).contDiff.comp_contDiffOn
    (((labelWeight (K := K)).contDiff.comp contDiff_snd).contDiffOn.clm_apply hc)

theorem cloud_value {g : XY × XY → ℝ} (h : SliceRegular g)
    {t : ℝ} {n : ℕ} (ht : 1 < t) (hn : t ≤ 2*n)
    (p : C(K,XY) × C(K,ℝ)) (hp : p.1 ∈ positions K) (x : Plane) :
    bandEval ht x (cloud μ (h.lift_cont hn) p) =
      ∫ k, p.2 k • (↑(g (xy x,p.1 k)) : ℂ) ∂μ := by
  unfold cloud
  rw [labelIntegral_apply, ← (bandEval ht x).integral_comp_comm (label_integrable μ _)]
  apply integral_congr_ae
  filter_upwards with k
  rw [labelWeight_apply,along_apply _ hp,map_smul,h.eval ht hn (hp (mem_univ k))]
end Dust.Spectral
