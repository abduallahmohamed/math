import Ring.ClockMultiplier

noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

def graphOperator (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    (motionGraph h × ℝ) →L[ℝ] (DiskOutput h × ℝ) :=
  let h : 1 < a := by linarith
  let z := (motionGraph h).subtypeL.comp (ContinuousLinearMap.fst ℝ (motionGraph h) ℝ)
  let v := (ContinuousLinearMap.fst ℝ (DiskVector h) (DiskVector h)).comp z
  let w := (ContinuousLinearMap.snd ℝ (DiskVector h) (DiskVector h)).comp z
  let t := ContinuousLinearMap.snd ℝ (motionGraph h) ℝ
  let c : DiskVector h →L[ℝ] DiskOutput h := clockTimes h
  ((c.comp w + (gravityMap (by linarith) hn).comp v -
    t.smulRight (show DiskOutput h from horizontal h))).prod ((centerMap h).comp v)

lemma sample_clock (h : 1 < a) (V : DiskVector h) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
    sampleMap h (turnXY θ (r,0)) (clockTimes h V) =
      (p normalizedWeight r : ℂ) * lapValue h V r θ := by
  erw [sampleMap_apply]
  unfold diskResult
  erw [clockTimes_apply h _ (turned_mem hr θ),speedSq,rad_turnXY]
  simp [rad,Real.sqrt_sq hr.1.le,lapValue,encode]
  ring

lemma sample_horizontal (h : 1 < a) {x : XY} (hx : x ∈ closedRegion 2) :
    sampleMap h x (horizontal h) = 1 := by
  erw [sampleMap_apply]
  unfold diskResult
  erw [horizontal_apply h hx]
  simp [encode]

theorem graph_injective (ha : 1 < a-2) (hn : a ≤ 2*n) :
    Function.Injective (graphOperator ha hn) := by
  let h : 1 < a := by linarith
  let h' : 1 < a-1 := by linarith
  rw [injective_iff_map_eq_zero]
  rintro ⟨z,t⟩ hz
  have hx : (show DiskOutput h from clockTimes h z.val.2) + gravityMap h' hn z.val.1 -
      t • (show DiskOutput h from horizontal h) = 0 := congrArg Prod.fst hz
  have hc : centerShift h z.val.1 = 0 := congrArg Prod.snd hz
  have he : SpinMotion h' hn z.val.1 t := by
    intro r hr θ
    have hh := congrArg (sampleMap h (turnXY θ (r,0))) hx
    rw [map_sub,map_add,map_smul,map_zero,sample_clock h _ hr θ,gravityMap_apply,
      sample_horizontal h (turned_mem hr θ),Complex.real_smul,mul_one (t : ℂ),sub_eq_zero] at hh
    rw [graph_laps ha z r hr]
    exact hh
  obtain ⟨hv,ht⟩ := augmented_kernel ha hn _ t z.property.1 he hc
  exact Prod.ext (graph_zero ha z hv) ht

end Dust.Spectral
