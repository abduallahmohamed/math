import Ring.ChartDerivative

noncomputable section
open Dust.Finite
open scoped BoundedContinuousFunction
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY}
set_option maxHeartbeats 1200000

theorem shape_derivative_c1 {hr : 1 < r-1} {x : Pair} (h : ContDiff ℝ 1 u)
    (hx : ShapeRep hr u x) (i : Fin 2) (p : Plane) :
    sobolevEmbed hr (partialOp r i x.1) p = ((fderiv ℝ u (xy p) (xy (axes i))).1 : ℂ) ∧
    sobolevEmbed hr (partialOp r i x.2) p = ((fderiv ℝ u (xy p) (xy (axes i))).2 : ℂ) := by
  have hl : HasDerivAt (fun t : ℝ => xy (p + t • axes i)) (xy (axes i)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (xy (axes i))).const_add (xy p))
  have hu := (h.differentiable one_ne_zero (xy p)).hasFDerivAt
  have hd := (show HasFDerivAt u (fderiv ℝ u (xy p)) (xy (p + (0:ℝ) • axes i)) by
    simpa using hu).comp_hasDerivAt (0:ℝ) hl
  have hf := embed_derivative hr x.1 i p
  have hg := embed_derivative hr x.2 i p
  simp only [fun q => (hx q).1,fun q => (hx q).2] at hf hg
  exact ⟨hf.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd.fst),
    hg.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd.snd)⟩

private theorem pair_bound {L : Coeff →L[ℝ] (Plane →ᵇ ℂ)} {x : Pair} {p : Plane}
    {v : XY} {d : ℝ} (h : L x.1 p = (v.1 : ℂ) ∧ L x.2 p = (v.2 : ℂ))
    (ha : ‖L x.1‖ ≤ d) (hb : ‖L x.2‖ ≤ d) : ‖v‖ ≤ d := by
  have h1 := ((L x.1).norm_coe_le_norm p).trans ha
  have h2 := ((L x.2).norm_coe_le_norm p).trans hb
  rw [h.1, Complex.norm_real] at h1
  rw [h.2, Complex.norm_real] at h2
  rw [Prod.norm_def]
  exact max_le h1 h2

private theorem op_bound (L : XY →L[ℝ] XY) {δ : ℝ} (hd : 0 < δ)
    (h0 : ‖L (1,0)‖ ≤ δ/2) (h1 : ‖L (0,1)‖ ≤ δ/2) : ‖L‖ ≤ δ := by
  apply L.opNorm_le_bound hd.le
  intro v
  have e : v = v.1 • ((1,0) : XY) + v.2 • ((0,1) : XY) := by ext <;> simp
  calc
    ‖L v‖ = ‖v.1 • L (1,0) + v.2 • L (0,1)‖ := by rw [← map_smul, ← map_smul, ← map_add, ← e]
    _ ≤ ‖v.1 • L (1,0)‖ + ‖v.2 • L (0,1)‖ := norm_add_le _ _
    _ ≤ ‖v‖ * (δ/2) + ‖v‖ * (δ/2) := by
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul (norm_fst_le v) h0 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le v) h1 (norm_nonneg _) (norm_nonneg _))
    _ = δ * ‖v‖ := by ring

theorem shape_bounds (hr : 1 < r-1) (δ : ℝ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {u : XY → XY} {x : Pair}, ShapeRep hr u x → ContDiff ℝ 1 u →
      ‖x‖ < η → ∀ p, ‖u p‖ ≤ δ ∧ ‖fderiv ℝ u p‖ ≤ δ := by
  let A := sobolevEmbed (show 1 < r by linarith)
  let B := (sobolevEmbed hr).comp (partialOp r 0)
  let C := (sobolevEmbed hr).comp (partialOp r 1)
  let L := A.prod (B.prod C)
  obtain ⟨η,hη,he⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x := 0))
    (δ/2) (by positivity)
  have small (z : Coeff) (hz : ‖z‖ < η) :
      ‖A z‖ ≤ δ/2 ∧ ‖B z‖ ≤ δ/2 ∧ ‖C z‖ ≤ δ/2 := by
    have hm := (he (show dist z 0 < η by simpa using hz)).le
    rw [map_zero, dist_zero_right] at hm
    simpa [L, Prod.norm_def, max_le_iff] using hm
  refine ⟨η,hη,?_⟩
  intro u x hx hu hn q
  obtain ⟨p,rfl⟩ := xy.surjective q
  have hf := small x.1 ((norm_fst_le x).trans_lt hn)
  have hg := small x.2 ((norm_snd_le x).trans_lt hn)
  have h0 := shape_derivative_c1 hu hx 0 p
  have h1 := shape_derivative_c1 hu hx 1 p
  rw [xy_axes.1] at h0
  rw [xy_axes.2] at h1
  refine ⟨(pair_bound (L := A) (x := x) (p := p) (hx p) hf.1 hg.1).trans (by linarith), ?_⟩
  exact op_bound _ hd (pair_bound (L := B) (x := x) (p := p) h0 hf.2.1 hg.2.1)
    (pair_bound (L := C) (x := x) (p := p) h1 hf.2.2 hg.2.2)

end Dust.Spectral
#print axioms Dust.Spectral.shape_bounds
