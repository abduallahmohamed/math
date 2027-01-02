import Ring.MoveCofactor
import Ring.MoveTest

noncomputable section
open MeasureTheory Filter Topology
namespace Dust.Spectral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartAdj (P : Space → Space) (x : Space) :=
  (LinearMap.toMatrix' (fderiv ℝ P x).toLinearMap).adjugate

def chartPair (P : Space → Space) (i : Fin 3) (F φ : Space → ℝ) :=
  ∑ j : Fin 3, ∫ x, (chartAdj P x j i * F x) * partialD j.succ φ x

theorem chartAdj_cont {P : Space → Space} (hP : ContDiff ℝ 1 P) (i j : Fin 3) :
    Continuous (fun x => chartAdj P x i j) := by
  have hc : Continuous (fun x => LinearMap.toMatrix' (fderiv ℝ P x).toLinearMap) := by
    apply continuous_matrix
    intro a b
    simp only [LinearMap.toMatrix'_apply]
    exact (continuous_apply a).comp
      ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact hc.matrix_adjugate.matrix_elem i j

lemma chartPair_integrable {P : Space → Space} {F φ : Space → ℝ}
    (hP : ContDiff ℝ 1 P) (hf : Continuous F) (hd : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (i j : Fin 3) :
    Integrable (fun x => (chartAdj P x j i * F x) * partialD j.succ φ x) := by
  have h : Continuous (partialD j.succ φ) :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs : HasCompactSupport (partialD j.succ φ) := hk.fderiv_apply ℝ _
  exact (((chartAdj_cont hP j i).mul hf).mul h).integrable_of_hasCompactSupport
    (hs.mul_left (f := fun x => chartAdj P x j i * F x))

/-- Change of variables in a weak spatial derivative test. -/
theorem moved_pairing (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ (i : Fin 3) (F ψ : Space → ℝ), Continuous F → ContDiff ℝ 1 ψ →
      HasCompactSupport (ψ ∘ movedPoint L v) →
      chartPair (movedPoint L v) i (F ∘ movedPoint L v) (ψ ∘ movedPoint L v) =
        ∫ x, F x * partialD i.succ ψ x := by
  filter_upwards [moved_integral L] with v hv
  intro i F ψ hf hd hk
  have hP : ContDiff ℝ 1 (movedPoint L v) := contDiff_id.add (L.smooth v)
  have hi := chartPair_integrable hP (hf.comp hP.continuous) (hd.comp hP) hk i
  rw [chartPair,← integral_finsetSum _ (fun j _ => hi j),hv (fun x => F x * partialD i.succ ψ x)]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm,cofactor_test hP hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [chartAdj,Function.comp_apply]
    ring

end Dust.Spectral
