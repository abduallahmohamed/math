import Ring.DivInject
import Ring.DivLeft
import Ring.DivClosed
noncomputable section
namespace Dust.Spectral
variable {s : ℝ} {n : ℕ}

/-- On any closed subspace where the lowering map agrees with a compact map,
divergence and curl have a bounded left inverse. -/
theorem div_inverse (hs : 0 ≤ s) (hn : s ≤ 2*n) (K : Op) (hk : IsCompactOperator K) :
    ∃ B : Op, ∀ x : Pair, inclusion hs x = K x → B ((lAction s).op x) = x := by
  let E := (inclusion hs - K).ker
  have : CompleteSpace E := (inclusion hs - K).isClosed_ker.completeSpace_coe
  let i := E.subtypeL
  let L := (lAction s).op.comp i
  have hL : Function.Injective L :=
    (div_injective hs).comp (show Function.Injective i from Subtype.val_injective)
  have eq (x : E) : i x = (sAction n hn).op (K (i x)) + (qAction n s).op (L x) := by
    have h : inclusion hs (i x) = K (i x) := sub_eq_zero.mp x.property
    rw [← h]
    exact (reconstruction n hs hn (i x)).symm
  have hc := div_closed i (fun _ => rfl) L (qAction n s).op
    ((sAction n hn).op.comp (K.comp i)) ((hk.comp_clm i).clm_comp _) eq hL
  obtain ⟨B,hB⟩ := div_left L hc
  refine ⟨i.comp B,fun x hx => ?_⟩
  have hx' : x ∈ E := sub_eq_zero.mpr hx
  exact congrArg i (hB ⟨x,hx'⟩)
end Dust.Spectral
