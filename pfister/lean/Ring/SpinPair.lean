import Ring.Spin
import Ring.ActualIntegral

noncomputable section
open Dust.Finite MeasureTheory Real Set
namespace Dust.Spin

variable {u : XY → XY} {k : NNReal} {s : Set XY} {ε : ℝ}

theorem radial_pos (h : LocalChart u k s) (he : 0 < ε) (he' : ε ≤ 1/24) :
    ∀ x ∈ s, 0 < 1+ε*(deform u x).1 := by
  intro x hx
  have hd : (deform u x).1^2+(deform u x).2^2 ≤ 4^2 := h.image_source x hx
  have hlow : -4 ≤ (deform u x).1 := by nlinarith [sq_nonneg (deform u x).2]
  linarith [mul_le_mul_of_nonneg_left hlow he.le]

theorem radial_pair_pos (h : LocalChart u k s) (hs : MeasurableSet s)
    (he : 0 < ε) (he' : ε ≤ 1/24) :
    let μ := volume.restrict s
    let f := radialForce ε (fun x => (deform u x).1) (fun x => (deform u x).2)
    ∀ᵐ p ∂μ.prod μ, 0 < f p + f p.swap := by
  intro μ f
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ s ∧ p.2 ∈ s ∧ p.2 ≠ p.1 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [ae_restrict_mem hs] with x hx
      filter_upwards [ae_restrict_mem hs,Measure.ae_ne μ x] with y hy hn using ⟨hx,hy,hn⟩
    · exact (measurable_fst hs).inter ((measurable_snd hs).inter
        (measurableSet_eq_fun measurable_snd measurable_fst).compl)
  filter_upwards [hpair] with p hp
  have hn : deform u p.2 ≠ deform u p.1 := h.left.injective.ne hp.2.2
  have hd : 0 < ((deform u p.1).1 - (deform u p.2).1)^2 +
      ((deform u p.1).2 - (deform u p.2).2)^2 := by
    by_contra! hbad
    apply hn
    apply Prod.ext
    · nlinarith [sq_nonneg ((deform u p.1).2 - (deform u p.2).2)]
    · nlinarith [sq_nonneg ((deform u p.1).1 - (deform u p.2).1)]
  have ex : 1+ε*(deform u p.2).1 + ε*((deform u p.1).1-(deform u p.2).1) =
      1+ε*(deform u p.1).1 := by ring
  have hpos := pair_pos he (radial_pos h he he' p.2 hp.2.1)
    (ex.symm ▸ radial_pos h he he' p.1 hp.1) hd
  rw [ex, neg_sub, neg_sub] at hpos
  exact hpos

end Dust.Spin
#print axioms Dust.Spin.radial_pos
#print axioms Dust.Spin.radial_pair_pos
