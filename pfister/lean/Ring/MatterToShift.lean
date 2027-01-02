import Ring.MatterSlice
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ}
theorem matter_to_shift {χ : ShiftCut r} {L : ScalarOp} {p : Space} {δ : ℝ}
    {H M : Metric} {S : VacuumOp}
    (hg : ∀ d, ContDiff ℝ 4 (slotsOf H d))
    (he : ∀ (ρ : ℝ) x i j, spaceLap (fun z => zoom p ρ H z i j) x =
      zoomRhs δ (zoom p ρ H) (ρ^2 • zoom p ρ M) x i j)
    (hm : MatterModel χ p H M)
    {κ : Space → ℝ} (hk : Continuous κ) (hi : ∀ x, radial x ≤ 2 → κ x = 1)
    {A : ℝ → JetDataAt} (tA : Tendsto A (𝓝 0) (𝓝 0))
    (hA : ∀ᶠ ρ in 𝓝 0, ∀ d, MatchesZoom κ p ρ (slotsOf H d) (A ρ d))
    (hs : ∀ᶠ ρ in 𝓝 (0:ℝ),
      let a := (frozenData δ H p,A ρ)
      (‖fderiv ℝ (fun u => shiftMap ((2:ℝ) • L) (S a) (0,u)) 0‖ < 1) ∧
      ContDiffAt ℝ ∞ (S a) (0,0) ∧
      ∀ᶠ y in 𝓝 ((0:Space),(0:Changes)),
        (∀ d, LocalRep 4 (y.2 d) (shiftDiff χ p ρ (slotsOf H d) (ρ • y.1))) →
        ∀ d : Slots, LocalRep 2 (S a y d) (fun x =>
          vacuumDiff χ δ y.1 (zoom p ρ H) (shiftMetric χ p ρ H (ρ • y.1)) x d.1 d.2)) :
    ShiftEquation χ L (slotsOf H) p := by
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  have hM := matter_slice ((2:ℝ) • L) hm hk hi tA hA
  obtain ⟨ρ,hρ,⟨hn,hg',hr⟩,R,hR,hR',hr'⟩ :=
    (hp.and ((hs.and hM).filter_mono nhdsWithin_le_nhds)).exists
  have hd := matter_difference (H:=H) χ (fun i j => (hg (i,j)).of_le (by norm_num)) (he ρ) hρ
  let a := (frozenData δ H p,A ρ)
  let T := fun y : Space × Changes => (ρ⁻¹ • y.1,y.2)
  have ht : ContDiffAt ℝ ∞ T (0,0) := by unfold T; fun_prop
  have ht0 : T (0,0) = (0,0) := by simp [T]
  have hT : Tendsto T (𝓝 (0,0)) (𝓝 (0,0)) := by simpa only [ht0] using ht.continuousAt.tendsto
  have hS : ContDiffAt ℝ ∞ ((S a + R) ∘ T) (0,0) :=
    ContDiffAt.comp _ (by rw [ht0]; exact hg'.add hR') ht
  refine ⟨ρ,(S a + R) ∘ T,hρ,shift_map_smooth L hS,?_,?_⟩
  · have eq : (fun u => shiftMap L ((S a + R) ∘ T) (0,u)) = (fun u => shiftMap L (S a + R) (0,u)) := by
      funext u d
      simp [shiftMap,T]
    rw [eq]
    exact shift_sum L hg' hR' hn hR
  filter_upwards [hT.eventually (hr.and hr'),continuousAt_fst.eventually hd] with y hy h
  intro hrep d
  have hh : ρ • (T y).1 = y.1 := smul_inv_smul₀ (ne_of_gt hρ) _
  have hv := rep_add (hy.1 (fun i => by rw [hh]; exact hrep i) d) (hy.2 (fun i => by rw [hh]; exact hrep i) d)
  rw [hh] at hv
  have eq := funext fun x => h x d.1 d.2
  unfold slotsOf
  rw [eq]
  exact hv


end Dust.Spectral.Spatial
