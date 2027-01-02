import Ring.RicciPair
noncomputable section
open scoped ContDiff
open ContinuousLinearMap
namespace Dust.Spectral
set_option maxHeartbeats 900000
variable {g : Metric} {f : Dust.Fields}

def slotGamma (g : Metric) (I : Tensor) (a b c : Index) (x : Space) :=
  ∑ l, I a l * lowerSlot g l b c x

def slotGauge (g : Metric) (I : Tensor) (j : Index) (x : Space) :=
  ∑ a, ∑ l, I a l * gaugeSlot g a l j x

def gammaProducts (g : Metric) (I : Tensor) (b c : Index) (x : Space) :=
  ∑ a, ∑ l, (slotGamma g I a a l x * slotGamma g I l b c x -
    slotGamma g I a c l x * slotGamma g I l b a x)

def gaugeProducts (g : Metric) (I : Tensor) (b c : Index) (x : Space) :=
  ∑ k, slotGamma g I k b c x * slotGauge g I k x

def quadRic (g : Metric) (I : Tensor) (b c : Index) (x : Space) :=
  (∑ a, ∑ l, slopePair g I a l b c x) + gammaProducts g I b c x +
    (gaugeProducts g I b c x + gaugeProducts g I c b x) / 2

lemma gamma_slot_eq (f : Dust.Fields) (a b c : Index) (x : Space) :
    f.Γ a b c x = slotGamma f.g (f.gi x) a b c x := by
  simp only [Dust.Fields.Γ,slotGamma,lowerSlot,metricD,← mul_div_assoc,Finset.sum_div]

variable (hg : ∀ i j, ContDiff ℝ ∞ (fun x => f.g x i j))
  (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j))
  (hs : ∀ x i j, f.g x i j = f.g x j i) (hinv : ∀ x, f.g x * f.gi x = 1)

include hg hi hs hinv

lemma gauge_pair_partial (b c : Index) (x : Space) :
    partialD b (f.gaugeCovector c) x =
      ∑ a, ∑ l, partialD b (mixedSlot f a l (gaugeSlot f.g a l c)) x := by
  rw [show f.gaugeCovector c = fun y => ∑ a, ∑ l, mixedSlot f a l (gaugeSlot f.g a l c) y
    from funext (gauge_lower hs hinv c)]
  exact mixedSlot_sum hi b x _ (fun a l => gaugeSlot_smooth hg a l c)

lemma gauge_flip_partial (c b : Index) (x : Space) :
    partialD c (f.gaugeCovector b) x =
      ∑ a, ∑ l, partialD c (mixedSlot f a l (gaugeSlot f.g l a b)) x := by
  have he : f.gaugeCovector b = fun y => ∑ a, ∑ l, mixedSlot f a l (gaugeSlot f.g l a b) y := by
    funext y
    rw [gauge_lower hs hinv,Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by
      rw [gi_symmetric hs hinv y l a]; rfl
  rw [he]
  exact mixedSlot_sum hi c x _ (fun a l => gaugeSlot_smooth hg l a b)


theorem reduced_pair (b c : Index) (x : Space) :
    f.reducedRic b c x = (∑ a, ∑ l, pairDerivative f a l b c x) +
      gammaProducts f.g (f.gi x) b c x +
      (gaugeProducts f.g (f.gi x) b c x + gaugeProducts f.g (f.gi x) c b x) / 2 := by
  unfold Dust.Fields.reducedRic Dust.Fields.ric Dust.Fields.gaugeDerivative
  rw [gauge_pair_partial hg hi hs hinv b c x, gauge_flip_partial hg hi hs hinv c b x]
  simp only [gamma_partial hg hi,gamma_slot_eq,gauge_lower hs hinv,pairDerivative,
    gammaProducts,gaugeProducts,slotGauge,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div]
  ring

theorem reduced_principal (b c : Index) (x : Space) :
    f.reducedRic b c x = quadRic f.g (f.gi x) b c x -
      metricTraceD2 f.g (f.gi x) b c x / 2 := by
  rw [reduced_pair hg hi hs hinv]
  simp only [pair_principal hg hi hs hinv,quadRic,Finset.sum_sub_distrib,← Finset.sum_div,
    metricTraceD2,metricDD,metricD]
  ring

end Dust.Spectral
