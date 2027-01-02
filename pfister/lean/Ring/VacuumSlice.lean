import Ring.VacuumModel
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 850000
variable {r : ℝ}

theorem vacuum_slice {χ : ShiftCut r} (L : ScalarOp) (h : VacuumModel χ) :
    ∃ (κ : Space → ℝ) (S : VacuumOp),
      ContDiff ℝ 2 κ ∧ (∀ x, 4 ≤ radial x → κ x = 0) ∧ ModelsVacuum χ κ S ∧
      ∀ᶠ a in 𝓝 (0:ZoomData), ‖fderiv ℝ (fun u => shiftMap L (S a) (0,u)) 0‖ < 1 := by
  obtain ⟨κ,S,hc,_,ho,hm,hf,hz⟩ := h
  refine ⟨κ,S,hc,ho,hm,?_⟩
  let F := fun z : ZoomData × Changes => shiftMap L (S z.1) (0,z.2)
  have hd : ContDiffAt ℝ 1 F (0,0) :=
    contDiffAt_pi.mpr fun d => L.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp hf d)
  apply small_slice hd
  filter_upwards [hz] with u hu
  funext d
  simp [F,shiftMap,hu]

theorem vacuum_to_shift {χ : ShiftCut r} {L : ScalarOp} {p : Space} {δ : ℝ}
    {H M : Metric} {S : VacuumOp}
    (hg : ∀ d, ContDiff ℝ 4 (slotsOf H d))
    (he : ∀ (ρ : ℝ) x i j, spaceLap (fun z => zoom p ρ H z i j) x =
      zoomRhs δ (zoom p ρ H) (ρ^2 • zoom p ρ M) x i j)
    (hm : ∀ᶠ z in 𝓝 p, M z = 0)
    {A : ℝ → JetDataAt}
    (hs : ∀ᶠ ρ in 𝓝 (0:ℝ),
      let a := (frozenData δ H p,A ρ)
      (‖fderiv ℝ (fun u => shiftMap L (S a) (0,u)) 0‖ < 1) ∧
      ContDiffAt ℝ ∞ (S a) (0,0) ∧
      ∀ᶠ y in 𝓝 ((0:Space),(0:Changes)),
        (∀ d, LocalRep 4 (y.2 d) (shiftDiff χ p ρ (slotsOf H d) (ρ • y.1))) →
        ∀ d : Slots, LocalRep 2 (S a y d) (fun x =>
          vacuumDiff χ δ y.1 (zoom p ρ H) (shiftMetric χ p ρ H (ρ • y.1)) x d.1 d.2)) :
    ShiftEquation χ L (slotsOf H) p := by
  have h₀ := vacuum_difference (H:=H) χ (fun i j => (hg (i,j)).of_le (by norm_num)) he hm
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,hd,hn,hg',hr⟩ := (hp.and
    (h₀.and (hs.filter_mono nhdsWithin_le_nhds))).exists
  let a := (frozenData δ H p,A ρ)
  let T := fun y : Space × Changes => (ρ⁻¹ • y.1,y.2)
  have ht : ContDiffAt ℝ ∞ T (0,0) := by unfold T; fun_prop
  have ht0 : T (0,0) = (0,0) := by simp [T]
  have hT : Tendsto T (𝓝 (0,0)) (𝓝 (0,0)) := by simpa only [ht0] using ht.continuousAt.tendsto
  have hS : ContDiffAt ℝ ∞ (S a ∘ T) (0,0) :=
    ContDiffAt.comp _ (by rw [ht0]; exact hg') ht
  refine ⟨ρ,S a ∘ T,hρ,shift_map_smooth L hS,?_,?_⟩
  · have eq : (fun u => shiftMap L (S a ∘ T) (0,u)) = (fun u => shiftMap L (S a) (0,u)) := by
      funext u d
      simp [shiftMap,T]
    rw [eq]
    exact hn
  filter_upwards [hT.eventually hr,continuousAt_fst.eventually hd] with y hy h
  intro hrep d
  have hh : ρ • (T y).1 = y.1 := smul_inv_smul₀ (ne_of_gt hρ) _
  have hv := hy (fun i => by rw [hh]; exact hrep i) d
  rw [hh] at hv
  have eq := funext fun x => h x d.1 d.2
  unfold slotsOf
  rw [eq]
  exact hv

end Dust.Spectral.Spatial
