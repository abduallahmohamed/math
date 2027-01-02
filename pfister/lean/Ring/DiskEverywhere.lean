import Ring.NewtonBranch
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Set Metric
namespace Dust.Spectral

lemma disk_everywhere {f g : XY → XY} (hf : ContinuousOn f (closedRegion 2))
    (hg : ContinuousOn g (closedRegion 2))
    (he : ∀ᵐ x ∂volume, x ∈ closedRegion 2 → f x = g x) :
    EqOn f g (closedRegion 2) := by
  have hs : MapsTo Finite.xy (closedBall (0:Plane) 2) (closedRegion 2) :=
    fun p => (in_disk p).mpr
  have ha : (f ∘ Finite.xy) =ᵐ[volume.restrict (closedBall (0:Plane) 2)] (g ∘ Finite.xy) := by
    apply (ae_restrict_iff' measurableSet_closedBall).mpr
    filter_upwards [xy_volume.quasiMeasurePreserving.ae he] with p hp
    exact fun h => hp (hs h)
  have hd : closedBall (0:Plane) 2 ⊆ closure (interior (closedBall 0 2)) := by
    rw [interior_closedBall _ (by norm_num),closure_ball _ (by norm_num)]
  have hm := Measure.eqOn_of_ae_eq ha (hf.comp Finite.xy.continuous.continuousOn hs)
    (hg.comp Finite.xy.continuous.continuousOn hs) hd
  intro x hx
  obtain ⟨p,rfl⟩ := Finite.xy.surjective x
  exact hm ((in_disk p).mp hx)

lemma chart_radius {e : ℝ} {u : XY → XY} {k : NNReal}
    (hc : LocalChart u k (closedRegion (3/2))) (he : e ∈ Ioc (0:ℝ) (1/24))
    {x : XY} (hx : x ∈ closedRegion 2) : 1/2 ≤ 1+e*(deform u x).1 := by
  have hs : x ∈ closedRegion 3 := by
    change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
    change x.1^2+x.2^2 ≤ (3:ℝ)^2
    linarith
  exact weight_positive he.1.le he.2 (p := deform u x) (hc.image_small hs).le

end Dust.Spectral
