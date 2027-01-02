import Ring.MatterToShift
noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

theorem window_slice {r : ℝ} {χ : ShiftCut r} (L : ScalarOp) (h : VacuumModel χ) :
    ∃ (κ : Space → ℝ) (S : VacuumOp),
      ContDiff ℝ 2 κ ∧ (∀ x, radial x ≤ 2 → κ x = 1) ∧ (∀ x, 4 ≤ radial x → κ x = 0) ∧ ModelsVacuum χ κ S ∧
      ∀ᶠ a in 𝓝 (0:ZoomData), ‖fderiv ℝ (fun u => shiftMap L (S a) (0,u)) 0‖ < 1 := by
  obtain ⟨κ,S,hc,hi,ho,hm,hf,hz⟩ := h
  refine ⟨κ,S,hc,hi,ho,hm,?_⟩
  let F := fun z : ZoomData × Changes => shiftMap L (S z.1) (0,z.2)
  have hd : ContDiffAt ℝ 1 F (0,0) :=
    contDiffAt_pi.mpr fun d => L.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp hf d)
  apply small_slice hd
  filter_upwards [hz] with u hu
  funext d
  simp [F,shiftMap,hu]

variable {s ε r : ℝ} {hs : 3/2 < s-1} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {W : E → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion hs} {φ : E → SourceArray hs r}

theorem SolvedTube.matter_shift {b : ℝ} {χ : ShiftCut b} (L : ScalarOp)
    (h : SolvedTube hs r ε x W δ τ v φ) (ha : 3/2 < s-4)
    (hd : Tendsto δ (𝓝 x) (𝓝 0)) (hm : VacuumModel χ) :
    ∀ᶠ y in 𝓝 x, let H := physicalBranch hs r (v y) (φ y)
                  ∀ p, MatterModel χ p H (spatialMatterRhs (δ y) ε (τ y) (W y) H) →
                    ShiftEquation χ L (slotsOf H) p := by
  obtain ⟨κ,S,hc,hi,ho,hM,hN⟩ := window_slice ((2:ℝ) • L) hm
  have ht := hN.and hM
  rw [show 𝓝 (0:ZoomData) = (𝓝 (0:FrozenData)) ×ˢ (𝓝 (0:JetDataAt)) from nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp ht
  filter_upwards [h.frozen_near hd hU,h.zoom_law ha] with y hy hh
  intro H p hp
  have hg : ∀ d, ContDiff ℝ 4 (slotsOf H d) := fun d => hh.1 d.1 d.2
  obtain ⟨A,tA,hA⟩ := zoom_data hc ho p hg
  refine matter_to_shift (A:=A) (S:=S) (δ:=δ y) hg (hh.2 p) hp hc.continuous hi tA hA ?_
  filter_upwards [tA.eventually hV,hA] with ρ hρ h'
  obtain ⟨hn,hs,hl⟩ := hUV (Set.mk_mem_prod (hy p) hρ)
  refine ⟨hn,hs,?_⟩
  filter_upwards [hl] with z hz
  exact hz (δ y) H p ρ rfl h' hg


end Dust.Spectral.Spatial
