import Ring.WaveDisk
import Ring.WaveAverage

noncomputable section
open Real Dust.Finite Dust.Clock Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ} {r : ℝ}
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048

def changeShape (ha : 1 < a-1) : DiskVector (show 1 < a by linarith) →L[ℝ] DiskInput ha :=
  ContinuousLinearMap.inl ℝ (DiskVector (show 1 < a by linarith)) (WeightH ha)

def gravityMap (ha : 1 < a-1) (hn : a ≤ 2*n) :
    DiskVector (show 1 < a by linarith) →L[ℝ] DiskOutput (show 1 < a by linarith) :=
  (fderiv ℝ (restrictedFlat ha hn (referenceCap ha)) (referenceInput ha)).comp (changeShape ha)

def gravityLap (ha : 1 < a-1) (hn : a ≤ 2*n) (V : DiskVector (show 1 < a by linarith))
    (r θ : ℝ) := sampleMap (show 1 < a by linarith) (turnXY θ (r,0)) (gravityLinear ha hn V)

lemma spin_kernel (h : 1 < a) (k : ℤ) (V : DiskVector h) (θ : ℝ) (hr : r ∈ Ioc (0:ℝ) 2)
    (y : XY) :
    modeKernel normalizedWeight (asC ∘ vectorValue h (spinVector h k V θ)) r y =
      circleMap 0 1 θ ^ (-(k-2)) * ((circleMap 0 1 θ)⁻¹ *
      modeKernel normalizedWeight (turnInput θ (asC ∘ vectorValue h V)) r y) := by
  by_cases hs : y ∈ closedRegion 2
  · have he (x : XY) (hx : x ∈ closedRegion 2) :=
      (readComplex_apply h x (spinVector h k V θ)).symm.trans (spin_apply h k V θ hx)
    have hn : circleMap 0 1 θ ≠ 0 := by simp
    simp only [modeKernel,turnInput,Function.comp_apply,he y hs,he _ (axis_mem hr),
      show -(k-2) = -k + 2 by ring,zpow_add₀ hn]
    norm_num
    field_simp
  · have hw : 1 ≤ rad y := by
      change ¬ y.1^2+y.2^2 ≤ (2:ℝ)^2 at hs
      exact le_sqrt_of_sq_le (by linarith)
    simp [modeKernel,normalizedWeight_spec.1.vacuum _ hw]

theorem gravity_spin (ha : 1 < a-1) (hn : a ≤ 2*n) (k : ℤ)
    (V : DiskVector (show 1 < a by linarith)) (θ : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) :
    let h : 1 < a := by linarith
    sampleMap h (r,0) (gravityLinear ha hn (spinVector h k V θ)) =
      circleMap 0 1 θ ^ (-(k-2)) * gravityLap ha hn V r θ := by
  intro h
  unfold gravityLap
  rw [gravity_integral ha hn _ hr,gravity_turned ha hn θ V hr]
  simp_rw [spin_kernel h k V θ hr]
  rw [integral_const_mul,integral_const_mul]

lemma gravityMap_apply (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) :
    gravityMap ha hn V = gravityLinear ha hn V := by
  rw [gravityMap,ContinuousLinearMap.comp_apply]
  unfold gravityLinear
  congr 1

lemma read_wave (h : 1 < a) (k j : ℤ) (V : DiskVector h) (L : DiskVector h →L[ℝ] ℂ)
    (f : ℝ → ℂ) (he : ∀ θ, L (spinVector h k V θ) = circleMap 0 1 θ ^ (-j) * f θ) :
    L (waveDisk h k V) = waveAvg j f := by
  rw [waveDisk,map_smul,Complex.real_smul,Complex.ofReal_inv,
    ← L.intervalIntegral_comp_comm ((spin_cont h k V).intervalIntegrable _ _)]
  simp_rw [he]
  rfl

theorem gravity_average (ha : 1 < a-1) (hn : a ≤ 2*n) (k : ℤ)
    (V : DiskVector (show 1 < a by linarith)) (hr : r ∈ Ioc (0:ℝ) 2) :
    let h : 1 < a := by linarith
    sampleMap h (r,0) (gravityLinear ha hn (waveDisk h k V)) =
      waveAvg (k-2) (gravityLap ha hn V r) := by
  intro h
  rw [← gravityMap_apply]
  apply read_wave h k (k-2) V ((sampleMap h (r,0)).comp (gravityMap ha hn))
  intro θ
  rw [ContinuousLinearMap.comp_apply,gravityMap_apply]
  exact gravity_spin ha hn k V θ hr

end Dust.Spectral
