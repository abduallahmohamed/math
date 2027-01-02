import Ring.MatterDifference
import Ring.ShiftSum

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

theorem matter_slice {r : ℝ} {χ : ShiftCut r} {p : Space} {H M : Metric}
    (L : ScalarOp) (hm : MatterModel χ p H M) {κ : Space → ℝ} (hk : Continuous κ)
    (hi : ∀ x, radial x ≤ 2 → κ x = 1) {A : ℝ → JetDataAt}
    (tA : Tendsto A (𝓝 0) (𝓝 0))
    (hA : ∀ᶠ ρ in 𝓝 0, ∀ d, MatchesZoom κ p ρ (slotsOf H d) (A ρ d)) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), ∃ T : Space × Changes → Changes,
      (‖fderiv ℝ (fun u => shiftMap L T (0,u)) 0‖ < 1) ∧
      ContDiffAt ℝ ∞ T (0,0) ∧
      ∀ᶠ y in 𝓝 ((0:Space),(0:Changes)),
        (∀ d, LocalRep 4 (y.2 d) (shiftDiff χ p ρ (slotsOf H d) (ρ • y.1))) →
        ∀ d, LocalRep 2 (T y d) (fun x => matterDiff χ p ρ M y.1 x d) := by
  obtain ⟨S,hs,hz,he⟩ := hm
  let T := fun a : MatterParam => fun y : Space × Changes => S (a,y)
  let F := fun z : MatterParam × Changes => shiftMap L (T z.1) (0,z.2)
  have hf : ContDiffAt ℝ 1 (fun z : MatterParam × Changes => S (z.1,0,z.2)) (0,0) :=
    (hs.self_of_nhds.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
      (f := fun z : MatterParam × Changes => (z.1,0,z.2)) _
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hd : ContDiffAt ℝ 1 F (0,0) :=
    contDiffAt_pi.mpr fun d => L.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp hf d)
  have h0 : ∀ᶠ u in 𝓝 (0:Changes), F (0,u) = 0 := by
    filter_upwards [hz] with u hu
    funext d
    simp [F,shiftMap,T,hu]
  have ht : Tendsto (fun ρ => (ρ,A ρ)) (𝓝 0) (𝓝 (0:MatterParam)) :=
    tendsto_id.prodMk_nhds tA
  have h := hs.and he
  rw [show 𝓝 (0:MatterInput) =
      (𝓝 (0:MatterParam)) ×ˢ (𝓝 ((0:Space),(0:Changes))) from nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp h
  filter_upwards [ht.eventually (small_slice hd h0),ht.eventually hU,hA] with ρ hn hρ ha
  refine ⟨T (ρ,A ρ),hn,?_,?_⟩
  · have hd' := (hUV (Set.mk_mem_prod hρ (mem_of_mem_nhds hV))).1
    exact hd'.comp (f := fun y => ((ρ,A ρ),y)) _ (contDiffAt_const.prodMk contDiffAt_id)
  filter_upwards [hV] with y hy
  exact (hUV (Set.mk_mem_prod hρ hy)).2 κ hk hi ha

end Dust.Spectral.Spatial
