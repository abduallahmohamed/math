import Ring.ForceHs

noncomputable section
open Set
namespace Dust.Spectral.Spatial
variable {s : ℝ}

/-- Pair the bounded decay amplitude with the Sobolev coordinate representing
the same physical source after multiplication by the mass weight. -/
def sourceSpace (hs : 3/2 < s-1) : Submodule ℝ (spatialAmp × Coeff) where
  carrier := {x | SourceRep hs x.2 x.1}
  zero_mem' := by intro p; simp
  add_mem' := by
    intro x y hx hy p
    simp [hx p,hy p,mul_add]
  smul_mem' := by
    intro c x hx p
    simp [hx p,Complex.real_smul,mul_left_comm]

theorem source_closed (hs : 3/2 < s-1) :
    IsClosed (sourceSpace hs : Set (spatialAmp × Coeff)) := by
  change IsClosed {x : spatialAmp × Coeff | ∀ p : Domain,
    sobolevEmbed hs x.2 p = ((massWeight p.ofLp * x.1 p.ofLp : ℝ) : ℂ)}
  rw [ofPred_forall]
  apply isClosed_iInter
  intro p
  exact isClosed_eq
    ((BoundedContinuousFunction.evalCLM ℝ p).continuous.comp
      ((sobolevEmbed hs).continuous.comp continuous_snd))
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((BoundedContinuousFunction.evalCLM ℝ p.ofLp).continuous.comp continuous_fst)))

instance source_complete (hs : 3/2 < s-1) : CompleteSpace (sourceSpace hs) :=
  @IsClosed.completeSpace_coe _ _ _ _ (source_closed hs)

theorem source_rep (hs : 3/2 < s-1) (x : sourceSpace hs) : SourceRep hs x.val.2 x.val.1 :=
  x.property

end Dust.Spectral.Spatial
