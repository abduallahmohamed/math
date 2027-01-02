import Ring.SliceProjected
import Ring.SliceEstimates
import Ring.FreeReadPath
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {s a b ε : ℝ} {bs : 1 < s-1} {ba : 1 < a-1} {bb : 1 < b-1}
    {k : 1 < s} {i : 1 < a} {j : 1 < b} {U G Y : XY → XY}

private theorem model_core {ba : 1 < (5:ℝ)-1} {bb : 1 < (4:ℝ)-1} {i : 1 < (5:ℝ)} {j : 1 < (4:ℝ)} (hs6 : 6 ≤ s) (hn : ∃ n : ℕ, s = n)
    {hs : 3/2 < s-1} {ha' : 3/2 < (5:ℝ)-1} {hb' : 3/2 < (4:ℝ)-1}
    {l : (4:ℝ) ≤ (5:ℝ)} {m : (5:ℝ) ≤ s} {z : StateAt k} {N : StateMap i} {P : StateMap j}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}
    {u : ℝ × StateAt i → Motion ha'} {ψ : ℝ × StateAt i → SourceArray ha' 8}
    {w : ℝ × StateAt j → Motion hb'} {θ : ℝ × StateAt j → SourceArray hb' 8}
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hx : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (hp : 0 < z.2) (ag : StateAgreement k j (l.trans m) hs hb' ε Y z)
    (high : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (mid : SolvedTube ha' 8 ε ((0:ℝ),lowerState k i m z)
      (stateChart i Y (lowerState k i m z)) Prod.fst (fun y => y.2.2) u ψ)
    (low : SolvedTube hb' 8 ε ((0:ℝ),lowerState k j (l.trans m) z)
      (stateChart j Y (lowerState k j (l.trans m) z)) Prod.fst (fun y => y.2.2) w θ)
    (hN : SimpleMotionMap i ε Y (lowerState k i m z) (fun y => branchMetric ha' 8 (u y) (ψ y)) N)
    (hP : SimpleMotionMap j ε Y (lowerState k j (l.trans m) z) (fun y => branchMetric hb' 8 (w y) (θ y)) P) :
    FreeEstimates bs ba bb k i j l m ε Y z (fun y => branchMetric hs 8 (v y) (φ y)) N P := by
  have hx' {d : ℝ} (hd : 1 < d) (h : d ≤ s) :
      EqOn Y (vectorValue hd (positionPart hd (lowerState k hd h z))) (closedRegion 2) := by
    intro x hxx
    rw [lower_position,lowerVector_value _ _ _ _ hxx,hx hxx]
  have hp5 : 0 < (lowerState k i m z).2 := by rw [lower_t]; exact hp
  have hp4 : 0 < (lowerState k j (l.trans m) z).2 := by rw [lower_t]; exact hp
  obtain ⟨_,_,_,R,hR⟩ := free_model hs bs (by linarith) hn he hy hx hp
  obtain ⟨_,_,_,G,hG⟩ := free_model ha' ba (by norm_num) ⟨5,by norm_num⟩ he hy (hx' i m) hp5
  obtain ⟨_,_,_,F,hF⟩ := free_model hb' bb (by norm_num) ⟨4,by norm_num⟩ he hy (hx' j (l.trans m)) hp4
  exact slice_estimates l m hs6 (by norm_num) le_rfl (by norm_num) F G R
    (hF.slice_data low hP he hp4 (by norm_num) ⟨4,by norm_num⟩ hy (hx' j (l.trans m)))
    (hG.slice_data mid hN he hp5 (by norm_num) ⟨5,by norm_num⟩ hy (hx' i m))
    hR.slice_smooth (FreeModel.slice_projected m le_rfl hG hF he hp)
    (FreeModel.slice_adjacent m le_rfl hR hG hF he hp)
    (hG.read_path high low ag he hx hp hs6)

theorem model_estimates (ha : a = 5) (hb : b = 4) (hs6 : 6 ≤ s) (hn : ∃ n : ℕ, s = n)
    {hs : 3/2 < s-1} {ha' : 3/2 < a-1} {hb' : 3/2 < b-1}
    {l : b ≤ a} {m : a ≤ s} {z : StateAt k} {N : StateMap i} {P : StateMap j}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}
    {u : ℝ × StateAt i → Motion ha'} {ψ : ℝ × StateAt i → SourceArray ha' 8}
    {w : ℝ × StateAt j → Motion hb'} {θ : ℝ × StateAt j → SourceArray hb' 8}
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hx : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    (hp : 0 < z.2) (ag : StateAgreement k j (l.trans m) hs hb' ε Y z)
    (high : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (mid : SolvedTube ha' 8 ε ((0:ℝ),lowerState k i m z)
      (stateChart i Y (lowerState k i m z)) Prod.fst (fun y => y.2.2) u ψ)
    (low : SolvedTube hb' 8 ε ((0:ℝ),lowerState k j (l.trans m) z)
      (stateChart j Y (lowerState k j (l.trans m) z)) Prod.fst (fun y => y.2.2) w θ)
    (hN : SimpleMotionMap i ε Y (lowerState k i m z) (fun y => branchMetric ha' 8 (u y) (ψ y)) N)
    (hP : SimpleMotionMap j ε Y (lowerState k j (l.trans m) z) (fun y => branchMetric hb' 8 (w y) (θ y)) P) :
    FreeEstimates bs ba bb k i j l m ε Y z (fun y => branchMetric hs 8 (v y) (φ y)) N P := by
  subst a
  subst b
  exact model_core hs6 hn he hy hx hp ag high mid low hN hP

end Dust.Spectral.Spatial
