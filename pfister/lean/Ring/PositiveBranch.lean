import Ring.ReducedCurve
import Ring.FieldBranchAt
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

theorem positive_branch :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    let hs : 3/2 < ((6:ℕ):ℝ)-1 := by norm_num
    ∀ u ∈ 𝓝 (0 : StateAt h), ∀ᶠ e in 𝓝[>] (0:ℝ),
      e ∈ Ioc (0:ℝ) (1/24) ∧ ∃ z ∈ u, ∃ Y, BaselineChart Y ∧ ChartMirror Y ∧
        EqOn Y (vectorValue h (positionPart h z)) (closedRegion 2) ∧
        NewtonSmooth e z.2 Y ∧ ∃ v φ,
          SolvedTube hs 8 e ((0:ℝ),z) (stateChart h Y z) Prod.fst (fun y => y.2.2) v φ ∧
          ∃ ψ, ReducedCurve h e Y z (fun q => branchMetric hs 8 (v q) (φ q)) ψ := by
  intro h hs u hu
  obtain ⟨t,ht,hv⟩ := newton_values_near (k:=h) (n:=3) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [field_branch_at _ (inter_mem hu ht),hv] with e hfield hval
  obtain ⟨he,z,⟨zu,zt⟩,a,b,c,d,f,g,i,j,k,l,W,hw,ha,hn,hr,⟨v,φ,hsol⟩,h₅,h₄⟩ := hfield
  exact ⟨he,z,zu,W,hw,hr,ha,hn,v,φ,hsol,hsol.reduced_curve he hw hr hn.2.2.2.1
    (by norm_num) ⟨6,rfl⟩ ha (hval he z zt d) d.2.1 d.2.2⟩

end Dust.Spectral.Spatial
