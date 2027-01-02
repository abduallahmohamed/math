import Ring.Gain

noncomputable section
open TemperedDistribution MeasureTheory
open scoped SchwartzMap Real Laplacian LineDeriv
namespace Dust.Spectral

abbrev B := besselPotential Plane ℂ (-2)
def scale : ℂ := ((2 * π)^2 : ℝ)

def smoothPart : ℕ → Field →L[ℂ] Field
  | 0 => ContinuousLinearMap.id ℂ Field
  | n+1 => B.comp (smoothPart n)

def reconstruct : ℕ → Field →L[ℂ] Field
  | 0 => 0
  | n+1 => B.comp (reconstruct n) - scale⁻¹ • B

theorem reconstruct_identity (n : ℕ) (f : Field) :
    smoothPart n f + reconstruct n (Δ f) = f := by
  induction n with
  | zero => simp [smoothPart,reconstruct]
  | succ n ih =>
    have hc : scale ≠ 0 := by unfold scale; positivity
    have hl : B (Δ f) = scale • (B f - f) := by
      rw [bessel_laplacian]
      exact (Complex.coe_smul _ _).symm
    simp only [smoothPart,reconstruct,ContinuousLinearMap.comp_apply,
      sub_apply,smul_apply,← add_sub_assoc,
      ← map_add,ih,hl,inv_smul_smul₀ hc,sub_sub_cancel]

theorem smooth_gain (n : ℕ) {s : ℝ} {f : Field} (hf : MemSobolev s 2 f) :
    MemSobolev (s+2*n) 2 (smoothPart n f) := by
  induction n with
  | zero => simpa [smoothPart] using hf
  | succ n ih =>
    simp only [smoothPart, ContinuousLinearMap.comp_apply,B,memSobolev_besselPotential_iff]
    exact ih.mono (by push_cast; linarith)

theorem reconstruct_gain (n : ℕ) {s : ℝ} {f : Field} (hf : MemSobolev (s-2) 2 f) :
    MemSobolev s 2 (reconstruct n f) := by
  induction n with
  | zero =>
    simp only [reconstruct, zero_apply]
    exact memSobolev_fun_zero _ _ _ _
  | succ n ih =>
    simp only [reconstruct, ContinuousLinearMap.comp_apply,sub_apply,
      smul_apply]
    have hi : MemSobolev s 2 (B f) := by
      rw [memSobolev_besselPotential_iff]
      exact hf.mono (by linarith)
    refine MemSobolev.sub ?_ (hi.smul _)
    rw [memSobolev_besselPotential_iff]
    exact ih.mono (by linarith)

def Q (n : ℕ) (d c : Field) :=
  (reconstruct n (dx d - dy c), reconstruct n (dy d + dx c))

theorem Q_identity (n : ℕ) (f g : Field) :
    (smoothPart n f,smoothPart n g) + Q n (divergence f g) (curl f g) = (f,g) := by
  obtain ⟨hu,hv⟩ := div_curl f g
  simp only [Q,hu,hv,Prod.mk_add_mk,reconstruct_identity]

theorem Q_gain (n : ℕ) {s : ℝ} {d c : Field}
    (hd : MemSobolev (s-1) 2 d) (hc : MemSobolev (s-1) 2 c) :
    MemSobolev s 2 (Q n d c).1 ∧ MemSobolev s 2 (Q n d c).2 := by
  constructor
  · apply reconstruct_gain
    rw [show s-2 = s-1-1 by ring]
    exact (hd.lineDerivOp (m := axes 0)).sub (hc.lineDerivOp (m := axes 1))
  · apply reconstruct_gain
    rw [show s-2 = s-1-1 by ring]
    exact (hd.lineDerivOp (m := axes 1)).add (hc.lineDerivOp (m := axes 0))

end Dust.Spectral
#print axioms Dust.Spectral.Q_identity
#print axioms Dust.Spectral.Q_gain
