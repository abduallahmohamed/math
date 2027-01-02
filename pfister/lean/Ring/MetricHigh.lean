import Ring.InteriorGain
import Ring.BranchTwice
import Ring.CompactNewton

noncomputable section
open Filter Topology Set
namespace Dust.Spectral.Spatial

private theorem bounded_on_cut {K : Set Space} (hk : IsCompact K)
    {f : Space → ℝ} (hf : Continuous f) : ∃ A : spatialAmp, ∀ x ∈ K, A x = f x := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  let g := fun p => max (-C) (min C (f p))
  have hc : Continuous g := continuous_const.max (continuous_const.min hf)
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨g,hc⟩ (2*|C|) ?_,?_⟩
  · intro x y
    change dist (g x) (g y) ≤ _
    rw [Real.dist_eq]
    have hl (p) : -C ≤ g p := le_max_left _ _
    have hu (p) : g p ≤ |C| :=
      max_le (neg_le_abs _) ((min_le_left _ _).trans (le_abs_self _))
    exact abs_le.mpr ⟨by linarith [hl x,hu y,le_abs_self C],
      by linarith [hu x,hl y,le_abs_self C]⟩
  · intro x hx
    have hx' := hC x hx
    rw [Real.norm_eq_abs,abs_le] at hx'
    exact (show max (-C) (min C (f x)) = f x by
      rw [min_eq_right hx'.2,max_eq_right hx'.1])

/-- The source only needs a Sobolev representative on the cutoff support. -/
theorem metric_high_local {s : ℝ} (hs : 3/2 < s) {U : Set Space} (χ : Cut U)
    {f : Space → ℝ} (hd : ContDiff ℝ 2 f) {a : Coeff}
    (ha : ∀ p : Domain, p.ofLp ∈ tsupport χ.val →
      sobolevEmbed hs a p = (spaceLap f p.ofLp : ℂ)) :
    ∃ x : Coeff, LocalRep (s+2) x (χ.val * f) := by
  obtain ⟨A,hA⟩ := bounded_on_cut χ.compact hd.continuous
  have hg (i : Fin 3) : Continuous (partialD i.succ f) :=
    (hd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  choose G hG using fun i => bounded_on_cut χ.compact (hg i)
  let ψ : Cut (tsupport χ.val) := ⟨χ.val,χ.smooth,χ.compact,Subset.rfl⟩
  obtain ⟨T,hT⟩ := interior_gain _ hs ψ
  exact ⟨_,hT (A,G,a) f ⟨hd,hA,hG,ha⟩⟩

theorem metric_high_transfer {s : ℝ} (hs : 3/2 < s-1) (h6 : s = 6) (r : ℝ) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : SourceArray hs r, ∀ i j, ∀ χ : FullCut,
    ∀ a : Coeff, (∀ p : Domain, p.ofLp ∈ tsupport χ.val →
      sobolevEmbed hs a p = (branchMetric hs r u b p.ofLp i j : ℂ)) →
    ∃ x : Coeff, LocalRep 7 x (χ.val * fun p => physicalBranch hs r u b p i j) := by
  filter_upwards [branch_classical hs r] with u hu
  intro b i j χ a ha
  obtain ⟨hd,he⟩ := hu b i j
  rw [show (7:ℝ) = s-1+2 by linarith]
  apply metric_high_local hs χ hd (a := a)
  rw [he]
  exact ha

theorem metric_high_fixed {s : ℝ} (hs : 3/2 < s-1) (r : ℝ) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ b : SourceArray hs r, ∀ i j, ∀ χ : FullCut,
    (∀ p ∈ tsupport χ.val, movedPoint (canonicalChart hs) u p = p) →
    ∃ x : Coeff, LocalRep (s-1+2) x
      (χ.val * fun p => physicalBranch hs r u b p i j) := by
  filter_upwards [branch_classical hs r,moved_regular (canonicalChart hs)] with u hu hm
  intro b i j χ hfix
  obtain ⟨hd,he⟩ := hu b i j
  apply metric_high_local hs χ hd (a := (b i j).val.1.val.2)
  intro p hp
  have hx : Function.invFun (movedPoint (canonicalChart hs) u) p.ofLp = p.ofLp := by
    exact hm.1.1 ((Function.rightInverse_invFun hm.1.2 p.ofLp).trans (hfix _ hp).symm)
  rw [he]
  simp only [branchMetric,movingDensity,hx]
  exact source_rep hs (b i j).val.1 p

theorem metric_high {s : ℝ} (hs : 3/2 < s-1) (h6 : s = 6) {r : ℝ}
    (b : SourceArray hs r) (i j : Index) (χ : FullCut) :
    ∃ x : Coeff, LocalRep 7 x (χ.val * fun p => physicalBranch hs r 0 b p i j) := by
  rw [show (7:ℝ) = s-1+2 by linarith]
  apply (metric_high_fixed hs r).self_of_nhds b i j χ
  intro p _
  simp [movedPoint]

end Dust.Spectral.Spatial
