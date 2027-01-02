import Ring.StrongColumn
import Ring.MovingGain

noncomputable section
open MeasureTheory Dust.Finite LineDeriv
namespace Dust.Spectral
variable {r : ℝ} {u : XY → XY} {ε : ℝ}
set_option maxHeartbeats 1200000

lemma inclusion_rotate (h : 0 ≤ r) (y : Pair) :
    inclusion h (rotate y) = rotate (inclusion h y) := by
  apply realize_injective 0
  rw [inclusion_spec]
  have e := inclusion_spec h y
  change (represent r y.2,represent r (-y.1)) =
    (represent 0 (inclusion h y).2,represent 0 (-(inclusion h y).1))
  rw [map_neg,map_neg]
  exact Prod.ext (congrArg Prod.snd e.symm) (congrArg Neg.neg (congrArg Prod.fst e.symm))

structure StrongChart (hr : 1 < r-1) (u : XY → XY) (ε : ℝ) where
  a : Coeff
  b : Coeff
  c : Coeff
  d : Coeff
  e : Coeff
  ac : Solenoidal (r-1) a c
  bd : Solenoidal (r-1) b d
  ha : ∀ p, sobolevEmbed hr a p = ((defectX u (xy p)).1 : ℂ)
  hb : ∀ p, sobolevEmbed hr b p = ((defectZ u (xy p)).1 : ℂ)
  hc : ∀ p, sobolevEmbed hr c p = ((defectX u (xy p)).2 : ℂ)
  hd : ∀ p, sobolevEmbed hr d p = ((defectZ u (xy p)).2 : ℂ)
  he : ∀ p, sobolevEmbed hr e p = (driftCoeff u ε (xy p) : ℂ)

namespace StrongChart
variable {hr : 1 < r-1} (C : StrongChart hr u ε)

def row : Pair →L[ℝ] Coeff :=
  (columnOp hr C.a C.c).comp first + (columnOp hr C.b C.d).comp second

def correctionOp : Op := C.row.prod (C.row.comp rotate) - strongDrift hr C.e

lemma row_spec {M : Op} (hm : FluxActs u M) (x : Pair) :
    represent (r-1) (C.row x) = fluxD M (inclusion (show 0 ≤ r by linarith) x) := by
  let v := inclusion (show 0 ≤ r by linarith) x
  let t := down r x
  have ht : realize (r-1) t = realize r x := inclusion_spec (show r-1 ≤ r by linarith) x
  have hv : realize (r-1) t = realize 0 v :=
    ht.trans (inclusion_spec (show 0 ≤ r by linarith) x).symm
  have h1 : represent (r-1) t.1 = (v.1 : Field) :=
    (congrArg Prod.fst hv).trans (zero_rep v.1)
  have h2 : represent (r-1) t.2 = (v.2 : Field) :=
    (congrArg Prod.snd hv).trans (zero_rep v.2)
  let y : Pair := (strongMul hr C.a t.1 + strongMul hr C.b t.2,
    strongMul hr C.c t.1 + strongMul hr C.d t.2)
  have ey : realize (r-1) y = realize 0 (M v) := by
    rw [← inclusion_spec (show 0 ≤ r-1 by linarith) y]
    apply congrArg (realize 0)
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [lower_ae hr y,(hm v).1,sobolevEmbed_ae hr _ _ h1,
        sobolevEmbed_ae hr _ _ h2] with p hp hm' hx hy
      rw [hp,hm',hx,hy]
      simp only [y,map_add,add_apply,strongMul_apply,C.ha,C.hb,
        Complex.real_smul]
    · apply Lp.ext
      have ly := lower_ae hr (rotate y)
      rw [inclusion_rotate] at ly
      filter_upwards [ly,(hm v).2,sobolevEmbed_ae hr _ _ h1,
        sobolevEmbed_ae hr _ _ h2] with p hp hm' hx hy
      change (inclusion (show 0 ≤ r-1 by linarith) y).2 p = sobolevEmbed hr y.2 p at hp
      rw [hp,hm',hx,hy]
      simp only [y,map_add,add_apply,strongMul_apply,C.hc,C.hd,
        Complex.real_smul]
  change represent (r-1) (columnOp hr C.a C.c x.1 + columnOp hr C.b C.d x.2) =
    (Lmap (realize 0 (M v))).1
  rw [← ey,map_add,← column_spec hr C.a C.c t.1 x.1 C.ac (congrArg Prod.fst ht),
    ← column_spec hr C.b C.d t.2 x.2 C.bd (congrArg Prod.snd ht)]
  change _ = divergence (represent (r-1) y.1) (represent (r-1) y.2)
  simp only [y,divergence,dx,dy,map_add,lineDerivOp_add]
  abel

theorem compatible {M D : Op} (hm : FluxActs u M) (hd : DriftActs u ε D) :
    Compatible (show 0 ≤ r by linarith) M D C.correctionOp := by
  intro x
  rw [correctionOp,sub_apply,map_sub,strongDrift_spec hr C.e C.he hd]
  exact congrArg (· - realize 0 (D (inclusion (show 0 ≤ r by linarith) x)))
    (Prod.ext (C.row_spec hm x)
      ((C.row_spec hm (rotate x)).trans (congrArg (fluxD M)
        (inclusion_rotate (show 0 ≤ r by linarith) x))))

theorem correction_bound :
    ‖C.correctionOp‖ ≤ ‖C.row‖ + ‖strongMul hr‖ * ‖C.e‖ * ‖down r‖ := by
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ (strongDrift_bound hr C.e)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [Prod.norm_def,max_le_iff]
  exact ⟨C.row.le_opNorm x,(C.row.le_opNorm (rotate x)).trans (by rw [rotate_norm])⟩

end StrongChart
end Dust.Spectral
