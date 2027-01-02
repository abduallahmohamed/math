import Ring.ArcLinear
import Ring.Schur
noncomputable section
open Dust.Finite Real Set ContinuousLinearMap
namespace Dust.Spectral
abbrev ArcData := ArcPath × XY

def arcLaunch : XY →L[ℝ] ArcPath where
  toFun x := ContinuousMap.const _ (launch x)
  map_add' x y := by ext <;> simp [launch]
  map_smul' c x := by ext <;> simp [launch]
  cont := by unfold launch; fun_prop

def arcGate : ArcPath →L[ℝ] XY where
  toFun f := gate (f arcEnd)
  map_add' f g := rfl
  map_smul' c f := rfl
  cont := by unfold gate; fun_prop

def arcSystem (J L : ArcPath →L[ℝ] ArcPath) : ArcData →L[ℝ] ArcData :=
  let P := fst ℝ ArcPath XY
  let Q := snd ℝ ArcPath XY
  (P - arcLaunch.comp Q - J.comp (L.comp P)).prod (arcGate.comp P)

lemma arc_system_surj (J L : ArcPath →L[ℝ] ArcPath) (hj : IsCompactOperator J)
    (hz : ∀ x, arcSystem J L x = 0 → x = 0) : Function.Surjective (arcSystem J L) := by
  let P := fst ℝ ArcPath XY
  let Q := snd ℝ ArcPath XY
  let I := inl ℝ ArcPath XY
  let K := inr ℝ ArcPath XY
  have c : IsCompactOperator (_root_.id : XY → XY) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  have c₁ := (c.comp_clm Q).clm_comp (I.comp arcLaunch)
  have c₂ := (hj.comp_clm (L.comp P)).clm_comp I
  have c₃ := (c.comp_clm (arcGate.comp P - Q)).clm_comp K
  apply Dust.Schur.scalar_surjective (one_ne_zero : (1:ℝ) ≠ 0) _ hz
  convert (c₁.neg.sub c₂).add c₃ using 1
  funext x
  rw [one_smul]
  change (x.1 - arcLaunch x.2 - J (L x.1),arcGate x.1) - x =
    - (arcLaunch x.2, (0 : XY)) - (J (L x.1), (0 : XY)) + ((0 : ArcPath),arcGate x.1 - x.2)
  apply Prod.ext <;> simp; abel
end Dust.Spectral
