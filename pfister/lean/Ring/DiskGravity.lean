import Ring.VectorLip
import Ring.ReferenceForce
import Ring.PointSample

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
open scoped NNReal
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 2048

def sampleMap (h : 1 < a) (x : XY) : DiskOutput h →L[ℝ] ℂ :=
  let ev := (realAt h (Finite.xy.symm x)).comp (extendH h)
  let fst := ev.comp (ContinuousLinearMap.fst ℝ (DiskH h) (DiskH h))
  let snd := ev.comp (ContinuousLinearMap.snd ℝ (DiskH h) (DiskH h))
  (fst.smulRight (1:ℂ) - snd.smulRight Complex.I : DiskVector h →L[ℝ] ℂ)

lemma sampleMap_apply (h : 1 < a) (x : XY) (v : DiskOutput h) :
    sampleMap h x v = encode (vectorValue h (diskResult h v) x) := by
  change (diskValue h (diskResult h v).1 x) • (1:ℂ) -
    (diskValue h (diskResult h v).2 x) • Complex.I = _
  simp [Complex.real_smul,encode,vectorValue]

def shiftInput (ha : 1 < a-1) (V : DiskVector (show 1 < a by linarith)) : DiskInput ha :=
  (V,0)

lemma along_shape (ha : 1 < a-1) (hn : a ≤ 2*n) (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    let f := restrictedFlat ha hn (referenceCap ha)
    ∀ᶠ t : ℝ in 𝓝 0, DiskForceEq h (diskResult h (f (referenceInput ha + t • shiftInput ha V)))
      (t • vectorValue h V) density (flatPart 1 0) (flatPart 0 1) := by
  intro h f
  obtain ⟨η,hη,hc⟩ := restricted_c1 ha hn (referenceCap ha)
  obtain ⟨_,_,he⟩ := hc.exists
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ‖t • V‖ < η :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hη)
  filter_upwards [hs] with t ht
  let x := referenceInput ha + t • shiftInput ha V
  have hx : diskArgs ha x = (t • V,diskDensity ha) := by
    change ((0,diskDensity ha) : DiskParams ha) + t • ((V,0) : DiskParams ha) = _
    simp
  have hv := (he x (by rw [hx]; exact ht) (by rw [hx]; exact reference_cap ha)).2.2.2
  have hu : vectorValue h (t • V) = t • vectorValue h V := by
    funext p
    simp [vectorValue,diskValue]
  rw [hx] at hv
  exact (show vectorValue h (t • V) = t • vectorValue h V from hu) ▸
    (show weightValue ha (diskDensity ha) = density from diskDensity_eq ha) ▸ hv

def gravityLinear (ha : 1 < a-1) (hn : a ≤ 2*n) (V : DiskVector (show 1 < a by linarith)) :=
  fderiv ℝ (restrictedFlat ha hn (referenceCap ha)) (referenceInput ha) (shiftInput ha V)

theorem gravity_integral (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) :
    sampleMap (show 1 < a by linarith) (r,0) (gravityLinear ha hn V) =
      ∫ y, modeKernel normalizedWeight (asC ∘ vectorValue (show 1 < a by linarith) V) r y := by
  let h : 1 < a := by linarith
  let F := restrictedFlat ha hn (referenceCap ha)
  let P := fun t : ℝ => referenceInput ha + t • shiftInput ha V
  have hp : HasDerivAt P (shiftInput ha V) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (shiftInput ha V)).const_add (referenceInput ha))
  have hf : HasFDerivAt F (fderiv ℝ F (referenceInput ha)) (P 0) := by
    rw [show P 0 = referenceInput ha by simp [P]]
    exact ((reference_agrees ha hn).1.differentiableAt one_ne_zero).hasFDerivAt
  have hd := (sampleMap h (r,0)).hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hp)
  have hv : Continuous (vectorValue h V) :=
    (shape_c1 (lift_shape ha (V,diskDensity ha))).continuous
  obtain ⟨K,hz⟩ := vector_lip ha V
  have he := point_deriv hr hv hz (F := fun t => diskResult h (F (P t))) (along_shape ha hn V)
  apply hd.unique
  simpa only [Function.comp_def,sampleMap_apply] using he

end Dust.Spectral
