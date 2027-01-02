import Ring.AngleLimit
import Ring.SignedSource

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Dust.Finite

def maskPairs := {p : XY | 9/2 ≤ p.1^2+p.2^2 ∧ p.1^2+p.2^2 ≤ 9} ×ˢ closedRegion 2

lemma mask_compact : IsCompact maskPairs := by
  have h : IsClosed {p : XY | 9/2 ≤ p.1^2+p.2^2} :=
    isClosed_le continuous_const (by fun_prop)
  have eq : maskPairs = ({p : XY | 9/2 ≤ p.1^2+p.2^2} ∩ closedRegion 3) ×ˢ closedRegion 2 := by
    norm_num [maskPairs, closedRegion, Set.inter_def]
  rw [eq]
  exact ((compact_closedRegion 3).inter_left h).prod (compact_closedRegion 2)

lemma mask_away : maskPairs ⊆ pairDomain := by
  rintro ⟨⟨x,y⟩,⟨s,t⟩⟩ ⟨⟨hl,hu⟩,hs⟩
  change s^2+t^2 ≤ (2:ℝ)^2 at hs
  change 9/2 ≤ x^2+y^2 at hl
  change x^2+y^2 ≤ 9 at hu
  change |s| < 10 ∧ |x-s| < 10 ∧ 0 < (x-s)^2+(y-t)^2
  have a : |s| < 3 := abs_lt.mpr (by constructor <;> nlinarith [sq_nonneg t])
  have b : |x| < 4 := abs_lt.mpr (by constructor <;> nlinarith [sq_nonneg y])
  refine ⟨by linarith, (abs_sub _ _).trans_lt (by linarith), ?_⟩
  apply away_sq (p := (x,y)) (y := (s,t))
  simp
  rintro rfl rfl
  linarith

theorem weighted_uniform (k : XY × XY → ℝ) (hk : ContDiff ℝ ∞ k) {a b : ℝ} (hu : a^2+b^2 ≤ 1) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p ∈ maskPairs,
      ‖iteratedFDeriv ℝ n (fun r : XY × XY => k r * sample id (radialPart e a b) r.2 r.1) p -
        iteratedFDeriv ℝ n (fun r => k r * flatPair a b r) p‖ < δ := by
  by_contra! bad
  obtain ⟨e, he, hbad⟩ := exists_seq_forall_of_frequently bad
  choose p hp hfar using hbad
  obtain ⟨y,hy,φ,hφ,lim⟩ := mask_compact.tendsto_subseq hp
  have h₁ := weighted_orders k hk hu (mask_away hy) (he.comp hφ.tendsto_atTop) lim n
  have hd : (y.1.1-y.2.1)^2+(y.1.2-y.2.2)^2 ≠ 0 := (mask_away hy).2.2.ne'
  have hc : ContDiffAt ℝ ∞ (flatPair a b) y := by
    unfold flatPair
    fun_prop (disch := exact hd)
  have hc := (hk.contDiffAt (x := y)).mul hc
  have h₂ := ((hc.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp lim
  have hz := (h₁.sub h₂).norm
  rw [sub_self, norm_zero] at hz
  obtain ⟨i,hi⟩ := (hz.eventually (gt_mem_nhds hδ)).exists
  exact (not_lt_of_ge (hfar (φ i))) hi
theorem uniform_orders {a b : ℝ} (hu : a^2+b^2 ≤ 1) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p ∈ maskPairs,
      ‖iteratedFDeriv ℝ n (fun r : XY × XY => sample id (radialPart e a b) r.2 r.1) p -
        iteratedFDeriv ℝ n (flatPair a b) p‖ < δ := by
  simpa only [one_mul] using weighted_uniform (fun _ => 1) contDiff_const hu n hδ
end Dust.Finite
