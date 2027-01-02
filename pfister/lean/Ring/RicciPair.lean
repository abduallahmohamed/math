import Ring.RicciSlot
import Ring.PrincipalTrace
noncomputable section
open scoped ContDiff
open ContinuousLinearMap
namespace Dust.Spectral
set_option maxHeartbeats 900000
variable {g : Metric} {f : Dust.Fields}

def mixedSlot (f : Dust.Fields) (a l : Index) (v : Space → ℝ) (x : Space) :=
  f.gi x a l * v x

def pairDerivative (f : Dust.Fields) (a l b c : Index) (x : Space) :=
  partialD a (mixedSlot f a l (lowerSlot f.g l b c)) x -
  partialD c (mixedSlot f a l (lowerSlot f.g l b a)) x -
  (partialD b (mixedSlot f a l (gaugeSlot f.g a l c)) x +
   partialD c (mixedSlot f a l (gaugeSlot f.g l a b)) x) / 2

variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => f.g x i j))
  (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j))
  (hs : ∀ x i j, f.g x i j = f.g x j i) (hinv : ∀ x, f.g x * f.gi x = 1)

include hg hi hinv

lemma mixedSlot_partial (d a l : Index) (x : Space) {v : Space → ℝ} (hv : ContDiff ℝ ∞ v) :
    partialD d (mixedSlot f a l v) x =
      invSlope f.g (f.gi x) d a l x * v x + f.gi x a l * partialD d v x := by
  unfold mixedSlot
  rw [slot_product (hi a l) hv,inverse_slope hg hi hinv]

include hs in
theorem pair_principal (a l b c : Index) (x : Space) :
    pairDerivative f a l b c x =
      slopePair f.g (f.gi x) a l b c x - f.gi x a l * metricDD f.g a l b c x / 2 := by
  unfold pairDerivative slopePair
  rw [mixedSlot_partial hg hi hinv _ _ _ _ (lowerSlot_smooth hg l b c),
    mixedSlot_partial hg hi hinv _ _ _ _ (lowerSlot_smooth hg l b a),
    mixedSlot_partial hg hi hinv _ _ _ _ (gaugeSlot_smooth hg a l c),
    mixedSlot_partial hg hi hinv _ _ _ _ (gaugeSlot_smooth hg l a b)]
  linear_combination f.gi x a l * principal_cancel hg hs a l b c x

omit hg hinv in
lemma mixedSlot_sum (d : Index) (x : Space) (v : Index → Index → Space → ℝ)
    (hv : ∀ a l, ContDiff ℝ ∞ (v a l)) :
    partialD d (fun y => ∑ a, ∑ l, mixedSlot f a l (v a l) y) x =
      ∑ a, ∑ l, partialD d (mixedSlot f a l (v a l)) x := by
  have hm (a l : Index) : ContDiff ℝ ∞ (mixedSlot f a l (v a l)) :=
    (hi a l).mul (hv a l)
  rw [slot_sum (v:=fun a y => ∑ l, mixedSlot f a l (v a l) y)
    (fun a => ContDiff.sum fun l _ => hm a l)]
  exact Finset.sum_congr rfl fun a _ => slot_sum (hm a) d x

omit hinv in
lemma gamma_partial (d a b c : Index) (x : Space) :
    partialD d (f.Γ a b c) x =
      ∑ l, partialD d (mixedSlot f a l (lowerSlot f.g l b c)) x := by
  have he : f.Γ a b c = fun y => ∑ l, mixedSlot f a l (lowerSlot f.g l b c) y := by
    funext y
    simp only [Dust.Fields.Γ,mixedSlot,lowerSlot,metricD,← mul_div_assoc,Finset.sum_div]
  rw [he]
  exact slot_sum (v:=fun l => mixedSlot f a l (lowerSlot f.g l b c))
    (fun l => (hi a l).mul (lowerSlot_smooth hg l b c)) d x

end Dust.Spectral
