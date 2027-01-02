import Ring.WeightedSource
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 300000

open Filter Topology
variable {s : ℝ}

theorem canonical_shells (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ L : weightedSource hs r →L[ℝ] Shells,
      (∀ b : weightedSource hs r, (b.val.1,L b) ∈ weightedSource hs r) ∧
      ∀ b c, amplitude hs r b = amplitude hs r c → L b = L c := by
  obtain ⟨A,hA⟩ := weighted_bands hs hr
  obtain ⟨χ,hχ⟩ := shell_cut
  obtain ⟨T,hT⟩ := cut_mul_exists hs χ.smooth χ.compact
  refine ⟨(T.compLeftContinuousBounded ℕ).comp A,?_,?_⟩
  · intro b j p hl hu
    change sobolevEmbed hs (T (A b j)) p =
      dyad r j ^ 4 • sobolevEmbed hs b.val.1.val.2 (dyad r j • p)
    have hp : p.ofLp ∈ band := ⟨by linarith,by linarith⟩
    rw [hT,hχ _ (by linarith) (by linarith),Complex.ofReal_one,one_mul,hA b j p hp,
      source_rescale hs 4 _ b.val.1]
    rfl
  · intro b c he
    apply BoundedContinuousFunction.ext
    intro j
    apply sobolevEmbed_injective hs
    apply BoundedContinuousFunction.ext
    intro p
    change sobolevEmbed hs (T (A b j)) p = sobolevEmbed hs (T (A c j)) p
    rw [hT,hT]
    by_cases hp : p.ofLp ∈ band
    · rw [hA b j p hp,hA c j p hp,he]
    · simp [χ.zero hp]

theorem amplitude_source (hs : 3/2 < s-1) {r : ℝ} (b c : weightedSource hs r)
    (he : amplitude hs r b = amplitude hs r c) : b.val.1 = c.val.1 := by
  change b.val.1.val.1 = c.val.1.val.1 at he
  apply Subtype.ext
  refine Prod.ext he ?_
  apply sobolevEmbed_injective hs
  apply BoundedContinuousFunction.ext
  intro p
  rw [source_rep hs b.val.1 p,source_rep hs c.val.1 p,he]

theorem source_projector (hs : 3/2 < s-1) {r : ℝ} (hr : 1 ≤ r) :
    ∃ P : weightedSource hs r →L[ℝ] weightedSource hs r,
      (∀ b, amplitude hs r (P b) = amplitude hs r b) ∧
      (∀ b c, P b = P c ↔ amplitude hs r b = amplitude hs r c) ∧
      ∀ b, P (P b) = P b := by
  obtain ⟨L,hL,he⟩ := canonical_shells hs hr
  let F := (ContinuousLinearMap.fst ℝ _ _).comp (weightedSource hs r).subtypeL
  let P := (F.prod L).codRestrict (weightedSource hs r) hL
  have h (b c) (ha : amplitude hs r b = amplitude hs r c) : P b = P c :=
    Subtype.ext (Prod.ext (amplitude_source hs b c ha) (he b c ha))
  have hp (b) : amplitude hs r (P b) = amplitude hs r b := rfl
  exact ⟨P,hp,fun b c => ⟨fun H => by rw [← hp b,← hp c,H],h b c⟩,
    fun b => h (P b) b rfl⟩

end Dust.Spectral.Spatial
