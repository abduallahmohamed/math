import Ring.DiskGravity

noncomputable section
open Dust.Finite Dust.Clock Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 2048

def amplitude (h : 1 < a) (V : DiskVector h) (r : ℝ) := (vectorValue h V (r,0)).1

lemma amplitude_cont (ha : 1 < a-1) (V : DiskVector (show 1 < a by linarith)) :
    Continuous (amplitude (show 1 < a by linarith) V) := by
  have hv : Continuous (vectorValue (show 1 < a by linarith) V) :=
    (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  exact hv.fst.comp (continuous_id.prodMk continuous_const)

def PureMode (h : 1 < a) (V : DiskVector h) (k : ℤ) :=
  IsMode (asC ∘ vectorValue h V) (amplitude h V) k

theorem disk_pair_kernel (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X Y : DiskVector (show 1 < a by linarith)) {m : ℕ} (hm : 1 ≤ m) :
    let h : 1 < a := by linarith
    PureMode h X (1-(m:ℤ)) → PureMode h Y (1+(m:ℤ)) →
    (∀ r ∈ Ioc (0:ℝ) 2, sampleMap h (r,0) (gravityLinear ha hn X) =
      ((p normalizedWeight r*((1+(m:ℝ))^2*amplitude h Y r):ℝ):ℂ)) →
    (∀ r ∈ Ioc (0:ℝ) 2, sampleMap h (r,0) (gravityLinear ha hn Y) =
      ((p normalizedWeight r*((1-(m:ℝ))^2*amplitude h X r):ℝ):ℂ)) →
    ∀ r ∈ Icc (0:ℝ) 2, amplitude h X r = (if m = 1 then amplitude h X 2 else 0) ∧
      amplitude h Y r = 0 := by
  intro h hx hy hl hh
  obtain ⟨_,hx'⟩ := vector_lip ha X
  obtain ⟨_,hy'⟩ := vector_lip ha Y
  exact normalizedWeight_spec.1.gravity_pair_kernel (amplitude_cont ha X) (amplitude_cont ha Y)
    hm hx hy hx' hy'
    (fun r hr => (gravity_integral ha hn X hr).symm.trans (hl r hr))
    (fun r hr => (gravity_integral ha hn Y hr).symm.trans (hh r hr))

theorem disk_radial_force (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    PureMode h X 1 →
    ∀ r ∈ Ioc (0:ℝ) 2, sampleMap h (r,0) (gravityLinear ha hn X) =
      ((-p normalizedWeight r * amplitude h X r:ℝ):ℂ) := by
  intro h hx r hr
  obtain ⟨_,hx'⟩ := vector_lip ha X
  have hm : PureMode h X (1-(↑(0:ℕ):ℤ)) := by simpa using hx
  rw [gravity_integral ha hn X hr,normalizedWeight_spec.1.gravity_low
    (amplitude_cont ha X) 0 hm hx' hr]
  simp [innerMode,moment]

end Dust.Spectral
