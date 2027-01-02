import Ring.PatchDecay
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ}
open Set

def realShell (hs : 3/2 < s) (r : ℝ) : Submodule ℝ Pieces where
  carrier := {z | z ∈ shellSpace hs 4 r ∧ ∀ p : Domain, (sobolevEmbed hs z.1 p).im = 0}
  zero_mem' := ⟨(shellSpace hs 4 r).zero_mem,fun p => by simp⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨(shellSpace hs 4 r).add_mem hu.1 hv.1,fun p => by simp [hu.2 p,hv.2 p]⟩
  smul_mem' := by
    intro c u hu
    exact ⟨(shellSpace hs 4 r).smul_mem c hu.1,fun p => by simp [Complex.real_smul,hu.2 p]⟩

theorem realShell_closed (hs : 3/2 < s) (r : ℝ) :
    IsClosed (realShell hs r : Set Pieces) := by
  change IsClosed ((shellSpace hs 4 r : Set Pieces) ∩
    {z : Pieces | ∀ p : Domain, (sobolevEmbed hs z.1 p).im = 0})
  apply (shellSpace_closed hs 4 r).inter
  rw [ofPred_forall]
  apply isClosed_iInter
  intro p
  exact isClosed_eq (Complex.continuous_im.comp
    (((BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed hs)).continuous.comp
      continuous_fst)) continuous_const

instance realShell_complete (hs : 3/2 < s) (r : ℝ) : CompleteSpace (realShell hs r) :=
  @IsClosed.completeSpace_coe _ _ _ _ (realShell_closed hs r)

def readSource (hs : 3/2 < s-1) (r : ℝ) : weightedSource hs r →L[ℝ] Pieces :=
  (sourcePair hs).comp (weightedSource hs r).subtypeL

theorem read_injective (hs : 3/2 < s-1) (r : ℝ) : Function.Injective (readSource hs r) := by
  intro x y h
  change (x.val.1.val.2,x.val.2) = (y.val.1.val.2,y.val.2) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ h₁)) h₂)
  apply BoundedContinuousFunction.ext
  intro p
  have he := source_rep hs x.val.1 (WithLp.toLp 2 p)
  rw [h₁,source_rep hs y.val.1 (WithLp.toLp 2 p)] at he
  have hp : 0 < massWeight p := by have := radius_nn p; unfold massWeight; positivity
  exact mul_left_cancel₀ hp.ne' (Complex.ofReal_injective he.symm)

theorem source_surject (hs : 3/2 < s-1) (hr : 1 ≤ r) (z : realShell hs r) :
    ∃ b, readSource hs r b = z.val := by
  let g := fun x => (1+radial x)^4 * scalar hs z.val.1 x
  have hg : Continuous g := ((continuous_const.add radial_cont).pow 4).mul
    (scalar_continuous hs _)
  let C := max ((1+r)^4 * ‖sobolevEmbed hs z.val.1‖) (3^4 * (‖sobolevEmbed hs‖ * ‖z.val.2‖))
  have hb (x) : ‖g x‖ ≤ C := by
    have hp := radius_nn x
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+radial x)^4),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
      (shell_decay hs hr z.property.1 (WithLp.toLp 2 x))
  let a := BoundedContinuousFunction.ofNormedAddCommGroup g hg C hb
  have ha : (a,z.val.1) ∈ sourceSpace hs := by
    intro p
    change sobolevEmbed hs z.val.1 p = ((massWeight p.ofLp * g p.ofLp : ℝ) : ℂ)
    have hp : 0 < 1 + radial p.ofLp := by linarith [radius_nn p.ofLp]
    unfold g massWeight
    rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 4 hp.ne')]
    exact Complex.ext rfl (z.property.2 p)
  exact ⟨⟨(⟨(a,z.val.1),ha⟩,z.val.2),z.property.1⟩,rfl⟩

theorem source_inverse (hs : 3/2 < s-1) (hr : 1 ≤ r) :
    ∃ L : realShell hs r →L[ℝ] weightedSource hs r, ∀ z, readSource hs r (L z) = z.val :=
  graph_lift (readSource hs r) (read_injective hs r) (realShell hs r).subtypeL
    (source_surject hs hr)

end Dust.Spectral.Spatial
