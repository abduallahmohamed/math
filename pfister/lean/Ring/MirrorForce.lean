import Ring.GraphOperator

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
open scoped ComplexConjugate
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 500000

lemma mirror_mem {x : XY} (hx : x ∈ closedRegion 2) : (x.1,-x.2) ∈ closedRegion 2 := by
  simpa [closedRegion] using hx

lemma mirror_volume (f : XY → ℂ) : (∫ y : XY, f (y.1,-y.2)) = ∫ y, f y := by
  have hm := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact hm.integral_comp ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).measurableEmbedding f

lemma mirror_integral {u : XY → XY}
    (hu : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    {x : XY} (hx : x ∈ closedRegion 2) :
    (∫ y, logSample u (x.1,-x.2) y) = conj (∫ y, logSample u x y) := by
  have he (z : XY) (hz : z ∈ closedRegion 2) :
      asC (deform u (z.1,-z.2)) = conj (asC (deform u z)) := by
    apply Complex.ext <;> simp [asC,deform,hu z hz,add_comm]
  rw [← mirror_volume,← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  have hd : density (y.1,-y.2) = density y := by simp [density,rad]
  rw [logSample,logSample,hd]
  by_cases hy : density y = 0
  · simp [hy]
  have hs : y.1^2+y.2^2 ≤ (3/2:ℝ)^2 := density_support hy
  have hm : y ∈ closedRegion 2 := by
    change y.1^2+y.2^2 ≤ (2:ℝ)^2
    linarith
  simp [he x hx,he y hm]

lemma mirror_encoded {h : 1 < a} {V : DiskVector h}
    (hv : ∀ x ∈ closedRegion 2, encode (vectorValue h V (x.1,-x.2)) =
      conj (encode (vectorValue h V x))) : Reflection h V := by
  intro x hx
  have hr := congrArg Complex.re (hv x hx)
  have hi := congrArg Complex.im (hv x hx)
  simp [encode] at hr hi
  exact Prod.ext hr (by linarith)

theorem mirror_flat {h : 1 < a} {V : DiskVector h} {u : XY → XY}
    (hu : Continuous u) (hs : Separated u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (hf : DiskForceEq h V u density (flatPart 1 0) (flatPart 0 1)) :
    Reflection h V := by
  apply mirror_encoded
  intro x hx
  rw [point_sample hu hs hf _ (mirror_mem hx),point_sample hu hs hf _ hx,mirror_integral hm hx]

end Dust.Spectral
