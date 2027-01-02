import Ring.ChartInputs
import Ring.FourierDiff

noncomputable section
open Dust.Finite FourierTransform
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {k : NNReal}
set_option maxHeartbeats 1200000

lemma embed_frequency (hr : 1 < r) (x : Coeff) :
    (sobolevEmbed hr x : Plane → ℂ) = 𝓕⁻ (specL hr x : Plane → ℂ) := by
  change (Real.Lp.fourierTransformInvCLM Plane ℂ (specL hr x) : Plane → ℂ) = _
  rw [Real.Lp.fourierTransformInvCLM_apply,Real.Lp.coe_fourierTransformInv]

theorem embed_derivative (hr : 1 < r-1) (x : Coeff) (i : Fin 2) (p : Plane) :
    HasDerivAt (fun t : ℝ => sobolevEmbed (show 1 < r by linarith) x (p + t • axes i))
      (sobolevEmbed hr (partialOp r i x) p) 0 := by
  have h : 1 < r := by linarith
  simp only [embed_frequency]
  apply fourierInv_hasDerivAt (l1_int _) (l1_int _)
  apply deriv_freq (specL_eq h x)
  rw [← (partial_exists r (axes i)).choose_spec]
  exact specL_eq hr (partialOp r i x)

def ShapeRep (hr : 1 < r-1) (u : XY → XY) (x : Pair) :=
  ∀ p, sobolevEmbed (show 1 < r by linarith) x.1 p = ((u (xy p)).1 : ℂ) ∧
    sobolevEmbed (show 1 < r by linarith) x.2 p = ((u (xy p)).2 : ℂ)

theorem shape_derivative {hr : 1 < r-1} {x : Pair} (h : SmallChange u k)
    (hx : ShapeRep hr u x) (i : Fin 2) (p : Plane) :
    sobolevEmbed hr (partialOp r i x.1) p = ((fderiv ℝ u (xy p) (xy (axes i))).1 : ℂ) ∧
    sobolevEmbed hr (partialOp r i x.2) p = ((fderiv ℝ u (xy p) (xy (axes i))).2 : ℂ) := by
  have hl : HasDerivAt (fun t : ℝ => xy (p + t • axes i)) (xy (axes i)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (xy (axes i))).const_add (xy p))
  have hu := (h.smooth.differentiable one_ne_zero (xy p)).hasFDerivAt
  have hd := (show HasFDerivAt u (fderiv ℝ u (xy p)) (xy (p + (0:ℝ) • axes i)) by
    simpa using hu).comp_hasDerivAt (0:ℝ) hl
  have hf := embed_derivative hr x.1 i p
  have hg := embed_derivative hr x.2 i p
  simp only [fun q => (hx q).1,fun q => (hx q).2] at hf hg
  exact ⟨hf.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd.fst),
    hg.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd.snd)⟩
end Dust.Spectral
