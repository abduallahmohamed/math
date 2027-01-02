import Ring.SpatialParam
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

abbrev Vec := Fin 3 → Coeff
abbrev Data := Coeff × (Fin 3 → Vec)
abbrev ScalarOp := Coeff →L[ℝ] Coeff

theorem rep_regular (s : ℝ) (x : Coeff) : MemSobolev s 2 (represent s x) :=
  ⟨x,(represented s x _).mp rfl⟩

theorem smooth_exists {s : ℝ} {n : ℕ} (hn : s ≤ 2*n) :
    ∃ T : ScalarOp, ∀ x, represent s (T x) = smoothPart n (represent 0 x) := by
  apply graph_lift (represent s) (represent_injective _)
    (((smoothPart n).restrictScalars ℝ).comp (represent 0))
  intro x
  obtain ⟨z,hz⟩ := (smooth_gain n (rep_regular 0 x)).mono (show s ≤ 0+2*n by linarith)
  exact ⟨z,(represented s z _).mpr hz⟩

theorem rec_exists (s : ℝ) (n : ℕ) (i : Fin 3) :
    ∃ T : ScalarOp, ∀ x, represent s (T x) = reconstruct n (D i (represent (s-1) x)) := by
  apply graph_lift (represent s) (represent_injective _)
    (((reconstruct n).restrictScalars ℝ).comp
      ((lineDerivOpCLM ℝ Field (axes i)).comp (represent (s-1))))
  intro x
  have h : MemSobolev (s-2) 2 (D i (represent (s-1) x)) := by
    rw [show s-2 = s-1-1 by ring]
    exact (rep_regular _ _).lineDerivOp (m := axes i)
  obtain ⟨z,hz⟩ := reconstruct_gain n h
  exact ⟨z,(represented s z _).mpr hz⟩

variable {s : ℝ} {n : ℕ}

def low (hn : s ≤ 2*n) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i => (smooth_exists hn).choose.comp (.proj i)

def high (s : ℝ) (n : ℕ) : Data →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i =>
    (rec_exists s n i).choose.comp (.fst ℝ _ _) +
      ∑ j : Fin 3, (rec_exists s n j).choose.comp
        (((ContinuousLinearMap.proj j : Vec →L[ℝ] Coeff)).comp (((ContinuousLinearMap.proj i : (Fin 3 → Vec) →L[ℝ] Vec)).comp (ContinuousLinearMap.snd ℝ Coeff (Fin 3 → Vec))))

theorem low_spec (hn : s ≤ 2*n) (x : Vec) (i : Fin 3) :
    represent s (low hn x i) = smoothPart n (represent 0 (x i)) :=
  (smooth_exists hn).choose_spec (x i)

theorem high_spec (s : ℝ) (n : ℕ) (b : Data) (i : Fin 3) :
    represent s (high s n b i) = reconstruct n
      (forcing i (represent (s-1) b.1) (fun j => represent (s-1) (b.2 i j))) := by
  unfold forcing
  rw [Fin.sum_univ_three]
  unfold high
  rw [ContinuousLinearMap.pi_apply,Fin.sum_univ_three]
  change represent s ((rec_exists s n i).choose b.1 +
    ((rec_exists s n 0).choose (b.2 i 0) + (rec_exists s n 1).choose (b.2 i 1) +
      (rec_exists s n 2).choose (b.2 i 2))) = _
  rw [map_add,map_add,map_add,(rec_exists s n i).choose_spec,
    (rec_exists s n 0).choose_spec,(rec_exists s n 1).choose_spec,(rec_exists s n 2).choose_spec]
  simp only [map_add]

end Dust.Spectral.Spatial
