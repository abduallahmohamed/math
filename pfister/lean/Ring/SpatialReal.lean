import Ring.ForceHs

noncomputable section
open Set
namespace Dust.Spectral.Spatial
variable {s : ℝ}

/-- Spatial vector fields whose Sobolev representatives are real at every point. -/
def realVec (h : 3/2 < s) : Submodule ℝ Vec where
  carrier := {u | ∀ i (p : Domain), (sobolevEmbed h (u i) p).im = 0}
  zero_mem' := by intro i p; simp
  add_mem' := by
    intro u v hu hv i p
    simp [hu i p, hv i p]
  smul_mem' := by
    intro c u hu i p
    simp [Complex.real_smul, hu i p]

theorem realVec_iff (h : 3/2 < s) (u : Vec) :
    u ∈ realVec h ↔ ∀ i (p : Domain), (sobolevEmbed h (u i) p).im = 0 := Iff.rfl

theorem realVec_closed (h : 3/2 < s) : IsClosed (realVec h : Set Vec) := by
  change IsClosed {u : Vec | ∀ i (p : Domain), (sobolevEmbed h (u i) p).im = 0}
  rw [ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [ofPred_forall]
  apply isClosed_iInter
  intro p
  exact isClosed_eq (Complex.continuous_im.comp
    (((BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed h)).continuous.comp
      (continuous_apply i))) continuous_const

instance realVecComplete (h : 3/2 < s) : CompleteSpace (realVec h) :=
  @IsClosed.completeSpace_coe _ _ _ _ (realVec_closed h)

theorem real_values (h : 3/2 < s) (u : realVec h) (i : Fin 3) (p : Domain) :
    sobolevEmbed h (u.val i) p = ((sobolevEmbed h (u.val i) p).re : ℂ) :=
  Complex.ext rfl ((realVec_iff h u.val).mp u.property i p)

end Dust.Spectral.Spatial
