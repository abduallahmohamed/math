import Ring.WeakIdentity

noncomputable section
open Dust.Finite MeasureTheory Set
namespace Dust.Spectral
variable {r : ℝ}

/-- Real-valued Sobolev fields in the complex coefficient space. -/
def realPlane (h : 1 < r) : Submodule ℝ Coeff where
  carrier := {x | ∀ p : Plane, (sobolevEmbed h x p).im = 0}
  zero_mem' := by intro p; simp
  add_mem' := by
    intro x y hx hy p
    simp [hx p, hy p]
  smul_mem' := by
    intro c x hx p
    simp [Complex.real_smul, hx p]

theorem realPlane_iff (h : 1 < r) (x : Coeff) :
    x ∈ realPlane h ↔ ∀ p : Plane, (sobolevEmbed h x p).im = 0 := Iff.rfl

theorem realPlane_closed (h : 1 < r) : IsClosed (realPlane h : Set Coeff) := by
  change IsClosed {x | ∀ p : Plane, (sobolevEmbed h x p).im = 0}
  rw [ofPred_forall]
  apply isClosed_iInter
  intro p
  exact isClosed_eq (Complex.continuous_im.comp
    (((BoundedContinuousFunction.evalCLM ℝ p).comp (sobolevEmbed h)).continuous))
      continuous_const

theorem realPlane_rep (h : 1 < r) (x : realPlane h) :
    Represents h x.val (fun q => realAt h (xy.symm q) x.val) := by
  intro p
  simp only [xy.symm_apply_apply]
  change sobolevEmbed h x.val p = ((sobolevEmbed h x.val p).re : ℂ)
  exact Complex.ext rfl ((realPlane_iff h x.val).mp x.property p)

private lemma real_of_rep {x y : Coeff} {f : XY → ℝ} (h : 1 < r)
    (hy : IsRealRep y f) (hx : represent r x = represent 0 y) : x ∈ realPlane h := by
  have he := sobolevEmbed_ae h x y (hx.trans (zero_rep y))
  have hi : (fun p => (sobolevEmbed h x p).im) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [he,hy] with p hp hq
    rw [← hp,hq]
    rfl
  exact (realPlane_iff h x).mpr (congrFun (Measure.eq_of_ae_eq hi
    (Complex.continuous_im.comp (sobolevEmbed h x).continuous) continuous_const))

theorem realPlane_of_realize {z v : Pair} {f g : XY → ℝ} (h : 1 < r)
    (hv : RealPair v f g) (hz : realize r z = realize 0 v) :
    z.1 ∈ realPlane h ∧ z.2 ∈ realPlane h :=
  ⟨real_of_rep h hv.1 (congrArg Prod.fst hz), real_of_rep h hv.2 (congrArg Prod.snd hz)⟩

end Dust.Spectral
#print axioms Dust.Spectral.realPlane_closed
#print axioms Dust.Spectral.realPlane_rep
#print axioms Dust.Spectral.realPlane_of_realize
