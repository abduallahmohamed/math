import Ring.PatchArithmetic
import Ring.ReducedPrincipal

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {s r : ℝ} {hs : 3/2 < s} {q : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private theorem ric_half {f : E → Space → ℝ} (hf : LocalPatch hs q r x f) :
    LocalPatch hs q r x (fun y p => f y p / 2) := by
  apply (hf.scale (contDiffAt_const (c := (1/2:ℝ)))).congr
  filter_upwards with y
  funext p
  rw [Pi.smul_apply,smul_eq_mul]
  ring

private theorem ric_sum {F : Index → E → Space → ℝ}
    (h : ∀ i, LocalPatch hs q r x (F i)) :
    LocalPatch hs q r x (fun y p => ∑ i, F i y p) := by
  apply (LocalPatch.sum Finset.univ (F := F) (fun i _ => h i)).congr
  filter_upwards with y
  funext p
  simp only [Finset.sum_apply]

theorem patch_quadRic {G : E → Metric} {I : E → Space → Tensor} {P : E → Space → Space}
    (hI : ∀ i j, LocalPatch hs 0 r x (fun y p => I y p i j))
    (hD : ∀ d i j, LocalPatch hs 2 r x (fun y p => partialD d (fun z => G y z i j) (P y p)))
    (i j : Index) : LocalPatch hs 4 r x (fun y p => quadRic (G y) (I y p) i j (P y p)) := by
  have hl (l b c : Index) :
      LocalPatch hs 2 r x (fun y p => lowerSlot (G y) l b c (P y p)) :=
    ric_half (((hD b l c).add (hD c l b)).sub (hD l b c))
  have hg (a l b : Index) :
      LocalPatch hs 2 r x (fun y p => gaugeSlot (G y) a l b (P y p)) :=
    (hD a l b).sub (ric_half (hD b a l))
  have hi (d a l : Index) :
      LocalPatch hs 2 r x (fun y p => invSlope (G y) (I y p) d a l (P y p)) :=
    (ric_sum fun b => (hI a b).mul (ric_sum fun c => (hD d b c).mul (hI c l))).neg
  have hΓ (a b c : Index) :
      LocalPatch hs 2 r x (fun y p => slotGamma (G y) (I y p) a b c (P y p)) :=
    ric_sum fun l => (hI a l).mul (hl l b c)
  have hγ (b : Index) :
      LocalPatch hs 2 r x (fun y p => slotGauge (G y) (I y p) b (P y p)) :=
    ric_sum fun a => ric_sum fun l => (hI a l).mul (hg a l b)
  have hp (a l : Index) :
      LocalPatch hs 4 r x (fun y p => slopePair (G y) (I y p) a l i j (P y p)) :=
    (((hi a a l).mul (hl l i j)).sub ((hi j a l).mul (hl l i a))).sub
      (ric_half (((hi i a l).mul (hg a l j)).add ((hi j a l).mul (hg l a i))))
  have h₁ : LocalPatch hs 4 r x (fun y p => gammaProducts (G y) (I y p) i j (P y p)) :=
    ric_sum fun a => ric_sum fun l =>
      ((hΓ a a l).mul (hΓ l i j)).sub ((hΓ a j l).mul (hΓ l i a))
  have h₂ (b c : Index) :
      LocalPatch hs 4 r x (fun y p => gaugeProducts (G y) (I y p) b c (P y p)) :=
    ric_sum fun k => (hΓ k b c).mul (hγ k)
  exact ((ric_sum fun a => ric_sum (hp a)).add h₁).add (ric_half ((h₂ i j).add (h₂ j i)))

end Dust.Spectral.Spatial
