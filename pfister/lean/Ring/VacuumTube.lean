import Ring.VacuumSlice
import Ring.CollarVacuum
noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1100000

variable {s ε r : ℝ} {hs : 3/2 < s-1} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {W : E → XY → XY}
    {δ τ : E → ℝ} {v : E → Motion hs} {φ : E → SourceArray hs r}

theorem SolvedTube.vacuum_shift {b : ℝ} {χ : ShiftCut b} (L : ScalarOp)
    (h : SolvedTube hs r ε x W δ τ v φ) (ha : 3/2 < s-4)
    (hd : Tendsto δ (𝓝 x) (𝓝 0)) (hm : VacuumModel χ) :
    ∀ᶠ y in 𝓝 x, let H := physicalBranch hs r (v y) (φ y)
                  ∀ p, (∀ᶠ q in 𝓝 p, spatialMatterRhs (δ y) ε (τ y) (W y) H q = 0) →
                    ShiftEquation χ L (slotsOf H) p := by
  obtain ⟨κ,S,hc,ho,hM,hN⟩ := vacuum_slice L hm
  have ht := hN.and hM
  rw [show 𝓝 (0:ZoomData) = (𝓝 (0:FrozenData)) ×ˢ (𝓝 (0:JetDataAt)) from nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp ht
  filter_upwards [h.frozen_near hd hU,h.zoom_law ha] with y hy hh
  intro H p hp
  have hg : ∀ d, ContDiff ℝ 4 (slotsOf H d) := fun d => hh.1 d.1 d.2
  obtain ⟨A,tA,hA⟩ := zoom_data hc ho p hg
  refine vacuum_to_shift (A:=A) (S:=S) (δ:=δ y) hg (hh.2 p) hp ?_
  filter_upwards [tA.eventually hV,hA] with ρ hρ h'
  obtain ⟨hn,hs,hl⟩ := hUV (Set.mk_mem_prod (hy p) hρ)
  refine ⟨hn,hs,?_⟩
  filter_upwards [hl] with z hz
  exact hz (δ y) H p ρ rfl h' hg

theorem SolvedTube.vacuum_regular {b : ℝ} {χ : ShiftCut b} {L : ScalarOp}
    (hL : LapRecovery b L)
    (h : SolvedTube hs r ε x W δ τ v φ) (ha : 3/2 < s-4)
    (hd : Tendsto δ (𝓝 x) (𝓝 0)) (hm : VacuumModel χ) :
    ∀ᶠ y in 𝓝 x, VacuumRegular (δ y) ε (τ y) (W y) (physicalBranch hs r (v y) (φ y)) := by
  filter_upwards [h.vacuum_shift L ha hd hm,h.zoom_law ha] with y hy hf
  intro p hp
  filter_upwards [hp.eventually_nhds] with q hq
  intro i j
  exact shift_equation_regular (g:=slotsOf (physicalBranch hs r (v y) (φ y))) (χ:=χ) (p:=q) hL (fun d => hf.1 d.1 d.2) (hy q hq) (i,j)

end Dust.Spectral.Spatial
