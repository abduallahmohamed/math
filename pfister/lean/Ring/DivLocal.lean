import Ring.DivInverse
import Ring.DivCut
import Ring.DivRecover
noncomputable section
open Dust.Finite MeasureTheory Metric Set
namespace Dust.Spectral
variable {r : ℝ} {n : ℕ}
set_option maxHeartbeats 1000000

theorem div_scalar_compact (h : 1 < r) :
    ∃ K : Coeff →L[ℝ] Coeff, IsCompactOperator K ∧
      ∀ (x v : Coeff) (u : XY → XY) (g : XY → ℝ),
        represent r x = (v : Field) → IsRealRep v (localized u g) → K x = v := by
  obtain ⟨T,hT⟩ := div_cut
  obtain ⟨J,hJ,hj⟩ := jet_compact (fun (_ : Unit) (p : DivBall) => realAt h p.val)
    (fun _ => (continuous_realAt h).comp continuous_subtypeVal)
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => C(DivBall,ℝ)) ()
  refine ⟨T.comp (P.comp J),(hJ.clm_comp P).clm_comp T,?_⟩
  intro x v u g he hr
  apply hT
  filter_upwards [sobolevEmbed_ae h x v he,hr] with p hp hv
  constructor
  · intro hm
    change v p = (J x () ⟨p,hm⟩ : ℂ)
    rw [hj]
    change v p = ((sobolevEmbed h x p).re : ℂ)
    rw [← hp,hv]
    simp
  · intro hm
    have hn : 3 < ‖p‖ := by simpa [mem_closedBall] using hm
    have hz : diskCutoff (Finite.xy p) = 0 := diskCutoff_zero (by rw [xy_norm_sq]; nlinarith)
    simpa [localized,hz] using hv

def LocalLeft (r : ℝ) (B : Op) :=
  ∀ (x v : Pair) (u : XY → XY) (F G : XY → ℝ),
    realize r x = realize 0 v → RealPair v (localized u F) (localized u G) →
    B ((lAction r).op x) = x

theorem div_local (h : 1 < r) (hn : r ≤ 2*n) : ∃ B : Op, LocalLeft r B := by
  obtain ⟨T,ht,hT⟩ := div_scalar_compact h
  let P := ContinuousLinearMap.fst ℝ Coeff Coeff
  let Q := ContinuousLinearMap.snd ℝ Coeff Coeff
  let I := ContinuousLinearMap.inl ℝ Coeff Coeff
  let D := ContinuousLinearMap.inr ℝ Coeff Coeff
  let K := I.comp (T.comp P) + D.comp (T.comp Q)
  have hk : IsCompactOperator K :=
    ((ht.comp_clm P).clm_comp I).add ((ht.comp_clm Q).clm_comp D)
  have hr : 0 ≤ r := by linarith
  obtain ⟨B,hB⟩ := div_inverse hr hn K hk
  refine ⟨B,?_⟩
  intro x v u F G he hv
  apply hB
  have hi : inclusion hr x = v := realize_injective 0 ((inclusion_spec hr x).trans he)
  have h1 := hT x.1 v.1 u F ((congrArg Prod.fst he).trans (zero_rep v.1)) hv.1
  have h2 := hT x.2 v.2 u G ((congrArg Prod.snd he).trans (zero_rep v.2)) hv.2
  rw [hi]
  change v = (T x.1,(0:Coeff)) + ((0:Coeff),T x.2)
  rw [h1,h2]
  simp
end Dust.Spectral
