import Ring.ActualIntegral

noncomputable section
open Dust.Finite MeasureTheory
namespace Dust.Spectral
variable {r : ℝ}
set_option maxHeartbeats 1600000

def kernelAt (u : XY → XY) (w : XY → ℝ) (U : XY → Scalar) (p q : XY) :=
  w q * sample (deform u) U q (deform u p)

def integrated (u : XY → XY) (w : XY → ℝ) (U : XY → Scalar) (p : XY) :=
  ∫ q in closedRegion (3/2), kernelAt u w U p q

def Proper (u : XY → XY) (w : XY → ℝ) (U : XY → Scalar) :=
  ∀ p ∈ closedRegion 2, IntegrableOn (kernelAt u w U p) (closedRegion (3/2))

def IntegralPair (h : 1 < r) (u : XY → XY) (w : XY → ℝ) (U V : XY → Scalar) :=
  Proper u w U ∧ Proper u w V ∧ DiskRegular h (integrated u w U) (integrated u w V)

lemma integral_pair {hr : 1 < r} {u : XY → XY} {k : NNReal} {w : XY → ℝ}
    {U V : XY → Scalar} {C D : ℝ} (h : LocalChart u k (closedRegion (3/2)))
    (hw : Continuous w) (hu : SampleBound u (closedRegion (3/2)) U C)
    (hv : SampleBound u (closedRegion (3/2)) V D)
    (hreg : DiskRegular hr (signedField u (closedRegion (3/2)) w U ∘ deform u)
      (signedField u (closedRegion (3/2)) w V ∘ deform u)) :
    IntegralPair hr u w U V := by
  obtain ⟨M,hM⟩ := (compact_closedRegion (3/2)).exists_bound_of_continuousOn hw.continuousOn
  have per {K : XY → Scalar} {B : ℝ} (hk : SampleBound u (closedRegion (3/2)) K B)
      (p : XY) (hp : p ∈ closedRegion 2) :=
    sample_integral h (measurableSet_closedRegion _) hw.measurable (le_max_right M 0)
      (fun q hq => (hM q hq).trans (le_max_left _ _)) hk p (by
        change p.1^2+p.2^2 ≤ 2^2 at hp
        change p.1^2+p.2^2 ≤ 3^2
        linarith)
  obtain ⟨z,hz⟩ := hreg
  refine ⟨fun p hp => (per hu p hp).1,fun p hp => (per hv p hp).1,z,?_⟩
  filter_upwards [hz] with p hp
  intro hq
  simpa only [Function.comp_apply,(per hu _ hq).2,(per hv _ hq).2,integrated,kernelAt]
    using hp hq

end Dust.Spectral
