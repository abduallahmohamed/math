import Ring.FreeRead
import Ring.FreeReadTransfer
import Ring.FreeTracePath
import Ring.SliceData

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

variable {s ε : ℝ} {Y : XY → XY} {hs : 3/2 < s-1}
    {k : 1 < s} {i : 1 < (5:ℝ)} {j : 1 < (4:ℝ)} {h : 5 ≤ s} {l : 4 ≤ s}
    {ba : 1 < (5:ℝ)-1} {ha : 3/2 < (5:ℝ)-1} {z : StateAt k}
    {W : FreeState ba → XY → XY} {u : FreeState ba → Motion ha}
    {θ : FreeState ba → SourceArray ha 8} {K : FreeState ba → DiskVector i}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}
    {w : ℝ × StateAt j → Motion fourthOrder} {ψ : ℝ × StateAt j → SourceArray fourthOrder 8}

private theorem proj_graph {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : b ≤ a)
    (y : ℝ × StateAt ha) :
    (stateProjection ha hb hab y).2.1 = lowerGraph ha hb hab y.2.1 := by
  rw [stateProjection_apply]
  rfl

private theorem proj_tau {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : b ≤ a)
    (y : ℝ × StateAt ha) :
    (stateProjection ha hb hab y).2.2 = y.2.2 := by
  rw [stateProjection_apply]
  exact lower_t _ _ _ _

private theorem proj_delta {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (hab : b ≤ a)
    (y : ℝ × StateAt ha) :
    (stateProjection ha hb hab y).1 = y.1 := by
  rw [stateProjection_apply]

theorem FreeModel.read_path (m : FreeModel ha ba ε Y (lowerState k i h z) W u θ K)
    (high : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (low : SolvedTube fourthOrder 8 ε ((0:ℝ),lowerState k j l z)
      (stateChart j Y (lowerState k j l z)) Prod.fst (fun y => y.2.2) w ψ)
    (ag : StateAgreement k j l hs fourthOrder ε Y z)
    (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hy : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (hp : 0 < z.2) (hs6 : 6 ≤ s) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ U, ExtendedMotion k (vectorValue k (positionPart k y.2)) U →
      ReadsKick ba (freeSlice ba K (stateProjection k i h y)) U
        (kickForce y.1 ε y.2.2 (stateChart k Y z y) (physicalBranch hs 8 (v y) (φ y)) 0) := by
  let A := freeState ba ∘ stateProjection k i h
  let B := stateProjection k j l
  have ht : Tendsto (fun y => (A y,B y)) (𝓝 ((0:ℝ),z))
      (𝓝 (freeState ba (0,lowerState k i h z),((0:ℝ),lowerState k j l z))) :=
    by
      have hT : Continuous (fun y => (A y,B y)) :=
        ((freeState_smooth ba).continuous.comp (stateProjection k i h).continuous).prodMk
          B.continuous
      have hh := hT.tendsto ((0:ℝ),z)
      dsimp only [A,B,Function.comp_apply] at hh
      rw [stateProjection_apply, stateProjection_apply] at hh
      exact hh
  have hp₀ : 0 < (lowerState k j l z).2 := by rw [lower_t]; exact hp
  have hj := FreeModel.read_joint (s:=5) (ε:=ε) (Y:=Y) (hs:=ha) (ba:=ba) (k:=i) (j:=j)
    (z:=lowerState k i h z) (w:=lowerState k j l z) (W:=W) (u:=u) (φ:=θ) (K:=K)
    (v:=w) (ψ:=ψ) m low he hp₀ (by norm_num)
  filter_upwards [ht.eventually hj.eventually_nhds,ag.kick_transfer hy high low] with y hJ hK
  intro U hu x hx
  obtain ⟨T,hT,hT0,htr⟩ := free_trace_path ba hs6 (by norm_num) le_rfl h (y:=y) hu
  let C := stateProjection k i h
  let F := fun p => (((C y).1,T p,(C y).2.2),B y)
  have hf : Tendsto F (𝓝 0) (𝓝 (A y,B y)) := by
    have hc : ContinuousAt F 0 := (continuousAt_const.prodMk
      (hT.prodMk continuousAt_const)).prodMk continuousAt_const
    have eq : F 0 = (A y,B y) := by
      change (((C y).1,T 0,(C y).2.2),B y) = (((C y).1,graphInput ba (C y).2.1,(C y).2.2),B y)
      rw [hT0,proj_graph k i h y]
    rw [← eq]
    exact hc
  have hx' : Tendsto (fun p : XY => x+p) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun p : XY => x+p) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [hf.eventually hJ,htr,hx'.eventually (rad_cont.continuousAt.eventually
    (gt_mem_nhds hx)),rad_cont.continuousAt.eventually
    (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad]))] with p hread ht' hxₚ hp'
  intro q hq
  rw [hq.unique ht']
  have heq := (proj_tau k i h y).trans (proj_tau k j l y).symm
  have hδ := (proj_delta k i h y).trans (proj_delta k j l y).symm
  dsimp only [F,C,B] at hread
  have hh := hread hδ heq U p hp'.le (extended_projected_chart j l hy y hu) ht' x hx hxₚ
  unfold freeSlice
  rw [← hK (x+p) hxₚ]
  rw [proj_delta k j l y,proj_tau k j l y] at hh
  exact hh

end Dust.Spectral.Spatial
