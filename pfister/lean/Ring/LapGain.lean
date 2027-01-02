import Ring.SobolevCoords
import Ring.GraphLift

noncomputable section
open TemperedDistribution LineDeriv Laplacian
namespace Dust.Spectral
set_option maxHeartbeats 900000

/-- A bounded lift on the pair of coordinates for f and Δf.  The low
frequencies come from f, so division by a vanishing symbol is unnecessary. -/
theorem lap_upgrade (s t : ℝ) :
    ∃ L : Pair →L[ℝ] Coeff, ∀ x y : Coeff, Δ (represent s x) = represent t y →
      represent (t+2) (L (x,y)) = represent s x := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((t+2-s)/2)
  let A := ((smoothPart n).restrictScalars ℝ).comp (represent s)
  let B := ((reconstruct n).restrictScalars ℝ).comp (represent t)
  obtain ⟨L,hL⟩ := graph_lift (represent (t+2)) (represent_injective _)
    (A.coprod B) (by
      rintro ⟨x,y⟩
      have hx : MemSobolev s 2 (represent s x) := ⟨x,(represented s x _).mp rfl⟩
      have hy : MemSobolev t 2 (represent t y) := ⟨y,(represented t y _).mp rfl⟩
      have ha : MemSobolev (t+2) 2 (A x) :=
        (smooth_gain n hx).mono (by linarith)
      have hb : MemSobolev (t+2) 2 (B y) :=
        reconstruct_gain n (hy.mono (by linarith))
      obtain ⟨z,hz⟩ := ha.add hb
      exact ⟨z,(represented (t+2) z _).mpr hz⟩)
  refine ⟨L,fun x y h => ?_⟩
  rw [hL]
  change smoothPart n (represent s x) + reconstruct n (represent t y) = _
  rw [← h,reconstruct_identity]

theorem lap_gain (s : ℝ) (x y : Coeff) (h : Δ (represent s x) = represent (s-1) y) :
    ∃! z : Coeff, represent (s+1) z = represent s x := by
  obtain ⟨L,hL⟩ := lap_upgrade s (s-1)
  have he := hL x y h
  rw [show s-1+2 = s+1 by ring] at he
  exact ⟨L (x,y),he,fun z hz => represent_injective _ (hz.trans he.symm)⟩

lemma lap_lower {s : ℝ} {f : Field} (hf : MemSobolev s 2 f) :
    MemSobolev (s-2) 2 (Δ f) := by
  rw [laplacian_eq_sum axes,Fin.sum_univ_two,show s-2 = s-1-1 by ring]
  exact ((hf.lineDerivOp (m := axes 0)).lineDerivOp (m := axes 0)).add
    ((hf.lineDerivOp (m := axes 1)).lineDerivOp (m := axes 1))

theorem lap_coord (s : ℝ) :
    ∃ D : Coeff →L[ℝ] Coeff, ∀ x, represent (s-2) (D x) = Δ (represent s x) := by
  apply graph_lift (represent (s-2)) (represent_injective _)
    ((laplacianCLM ℝ Plane Field).comp (represent s))
  intro x
  have hx : MemSobolev s 2 (represent s x) := ⟨x,(represented s x _).mp rfl⟩
  obtain ⟨y,hy⟩ := lap_lower hx
  exact ⟨y,(represented (s-2) y _).mpr hy⟩

/-- Whole-plane regularity for Δ^k, with a bounded linear recovery map
from the initial coordinate and the coordinate of the iterated Laplacian. -/
theorem lap_iterate_upgrade (k : ℕ) (s t : ℝ) :
    ∃ L : Pair →L[ℝ] Coeff, ∀ x y : Coeff,
      (fun f : Field => Δ f)^[k] (represent s x) = represent t y →
      represent (t+2*k) (L (x,y)) = represent s x := by
  induction k generalizing s with
  | zero =>
    refine ⟨ContinuousLinearMap.snd ℝ Coeff Coeff,fun x y h => ?_⟩
    simpa using h.symm
  | succ k ih =>
    obtain ⟨D,hD⟩ := lap_coord s
    obtain ⟨L,hL⟩ := ih (s-2)
    obtain ⟨U,hU⟩ := lap_upgrade s (t+2*k)
    let A := L.comp (D.prodMap (ContinuousLinearMap.id ℝ Coeff))
    refine ⟨U.comp ((ContinuousLinearMap.fst ℝ Coeff Coeff).prod A),fun x y h => ?_⟩
    rw [Function.iterate_succ_apply] at h
    have ha : Δ (represent s x) = represent (t+2*k) (A (x,y)) := by
      rw [← hD]
      exact (hL (D x) y (by rw [hD]; exact h)).symm
    rw [show t+2*(↑(k+1 : ℕ)) = t+2*k+2 by push_cast; ring]
    exact hU x _ ha

/-- The two bootstrap steps in the paper use m = 5 and m = 6. -/
theorem lap_bootstrap (k : ℕ) (m : ℝ) (x y : Coeff)
    (h : (fun f : Field => Δ f)^[k] (represent (2*k+m-1) x) = represent m y) :
    ∃! z : Coeff, represent (2*k+m) z = represent (2*k+m-1) x := by
  obtain ⟨L,hL⟩ := lap_iterate_upgrade k (2*k+m-1) m
  have he := hL x y h
  rw [add_comm m] at he
  exact ⟨L (x,y),he,fun z hz => represent_injective _ (hz.trans he.symm)⟩

end Dust.Spectral
