import Ring.RealPair

noncomputable section
open MeasureTheory Set Dust.Finite Real
namespace Dust.Spectral

variable {M D : Op} {u : XY → XY} {F G w : XY → ℝ} {ε : ℝ} {s : Set XY} {v : Pair}

lemma localized_neg (u : XY → XY) (F : XY → ℝ) :
    localized u (-F) = -localized u F := by ext; simp [localized]

def Forcing (u : XY → XY) (s : Set XY) (w : XY → ℝ) (ε : ℝ)
    (F G : XY → ℝ) (b : Fields) : Prop :=
  ∀ (l : ℂ →L[ℝ] ℝ) (φ : Probe),
    l (b.1 φ) =
      2*π*(∫ i in s, w i * (probe l φ i / radialWeight ε (deform u i))) +
        bandPair u F G (probe l φ) ∧
    l (b.2 φ) = bandPair u G (-F) (probe l φ)

lemma field_ext {a b : Field} (h : ∀ (l : ℂ →L[ℝ] ℝ) (φ : Probe), l (a φ) = l (b φ)) :
    a = b := by
  ext1 φ
  exact Complex.ext (h Complex.reCLM φ) (h Complex.imCLM φ)

theorem distribution_eq {b : Fields}
    (hm : FluxActs u M) (hd : DriftActs u ε D)
    (hv : RealPair v (localized u F) (localized u G)) (hb : Forcing u s w ε F G b)
    (he : ∀ ψ, ContDiff ℝ 1 ψ → fluxEquation u s w ε F G ψ) :
    Lmap (realize 0 v) = realize (-1) (weakOp M D v) + b := by
  rw [weak_spec]
  apply Prod.ext
  · apply field_ext
    intro l φ
    change l ((Lmap (realize 0 v)).1 φ) = l (fluxD M v φ - (realize 0 (D v)).1 φ + b.1 φ)
    rw [map_add,map_sub,div_test hv,flux_test hm hv,drift_test hd hv.1,(hb l φ).1]
    have hh := (he _ (probe_smooth l φ)).1
    unfold flatTest at hh
    rw [hh]
    ring
  · apply field_ext
    intro l φ
    have hv' : RealPair (rotate v) (localized u G) (localized u (-F)) := by
      rw [localized_neg]
      exact hv.rotate_pair
    have hz : (realize 0 (D v)).2 = 0 := by
      change represent 0 (D v).2 = 0
      rw [(hd v).2,map_zero]
    change l ((Lmap (realize 0 v)).2 φ) =
      l (fluxD M (rotate v) φ - (realize 0 (D v)).2 φ + b.2 φ)
    rw [hz,zero_apply,sub_zero,map_add,curl_rotate,div_test hv',flux_test hm hv',(hb l φ).2]
    have hh := (he _ (probe_smooth l φ)).2
    unfold flatTest at hh
    rw [hh]
    ring

end Dust.Spectral
