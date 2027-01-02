import Ring.SpatialAlgebra
import Ring.SpatialDiv

noncomputable section
open MeasureTheory TemperedDistribution LineDeriv
namespace Dust.Spectral.Spatial

private theorem diff_exists (s : ℝ) (i : Fin 3) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ x, represent (s-1) (T x) = D i (represent s x) := by
  apply graph_lift (represent (s-1)) (represent_injective _)
    ((lineDerivOpCLM ℝ Field (axes i)).comp (represent s))
  intro x
  have h : MemSobolev s 2 (represent s x) := ⟨x,(represented s x _).mp rfl⟩
  obtain ⟨z,hz⟩ := h.lineDerivOp (m := axes i)
  exact ⟨z,(represented (s-1) z _).mpr hz⟩

/-- Coordinate differentiation maps Hˢ continuously into Hˢ⁻¹. -/
def diff (s : ℝ) (i : Fin 3) : Coeff →L[ℝ] Coeff := (diff_exists s i).choose

theorem diff_spec (s : ℝ) (i : Fin 3) (x : Coeff) :
    represent (s-1) (diff s i x) = D i (represent s x) :=
  (diff_exists s i).choose_spec x

private theorem lower_exists {s t : ℝ} (h : t ≤ s) :
    ∃ T : Coeff →L[ℝ] Coeff, ∀ x, represent t (T x) = represent s x := by
  apply graph_lift (represent t) (represent_injective _) (represent s)
  intro x
  have hx : MemSobolev s 2 (represent s x) := ⟨x,(represented s x _).mp rfl⟩
  obtain ⟨z,hz⟩ := hx.mono h
  exact ⟨z,(represented t z _).mpr hz⟩

/-- The Sobolev inclusion preserves the represented distribution. -/
def lower {s t : ℝ} (h : t ≤ s) : Coeff →L[ℝ] Coeff := (lower_exists h).choose

theorem lower_spec {s t : ℝ} (h : t ≤ s) (x : Coeff) :
    represent t (lower h x) = represent s x :=
  (lower_exists h).choose_spec x

end Dust.Spectral.Spatial
