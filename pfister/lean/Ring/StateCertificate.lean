import Ring.PositiveBranch
import Ring.MotionData
import Ring.StateCompatibility
import Ring.StateMatch
noncomputable section
open scoped ContDiff
open Dust.Finite Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096


def MotionResponse {s : ℝ} (h : 1 < s) (ε : ℝ) (z : StateAt h)
    (N : StateAt h → mirrorDisk h × ℝ) (Y : XY → XY)
    (B : ℝ × StateAt h → Metric) : Prop :=
  ∃ M : ℝ × StateAt h → mirrorDisk h × ℝ, ContDiffAt ℝ ∞ M (0,z) ∧
    (∀ᶠ w in 𝓝 z, M (0,w) = N w) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),z), 0 < p.1 → M p = 0 →
      SmoothState h p.2 ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => poissonMetric (B p) x i j)) ∧
      MotionLaw p.1 ε p.2.2 (stateChart h Y z p) (poissonMetric (B p))

set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY}
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

theorem SolvedTube.motion_response
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (hm : ChartMirror Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    {N : StateAt k → mirrorDisk k × ℝ}
    (hd : MotionData k ε z N Y (fun q => branchMetric hs 8 (v q) (φ q))) :
    MotionResponse k ε z N Y (fun q => branchMetric hs 8 (v q) (φ q)) := by
  obtain ⟨M,hM,hrep⟩ := h.motion_family he hy hm hp ha hn heq hd.1
  refine ⟨M,hM,?_,?_⟩
  · have ht : Tendsto (fun w => ((0:ℝ),w)) (𝓝 z) (𝓝 ((0:ℝ),z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hrep,hd.2.1] with w hw hw'
    exact hw.unique hw'
  filter_upwards [hrep,hd.2.2] with y hy' hs'
  intro hpos heM
  rw [heM] at hy'
  exact ⟨(hs' hpos hy').1,(hs' hpos hy').2,hy'.zero⟩

def RootRegularity (k : 1 < s) (ε : ℝ) (z : StateAt k) (Y : XY → XY)
    (B : ℝ × StateAt k → Metric) : Prop :=
  ∀ᶠ y in 𝓝 ((0:ℝ),z), 0 < y.1 → RepresentsMotion k ε Y z B y 0 →
    SmoothState k y.2 ∧ ∀ i j, ContDiff ℝ ∞ (fun x => poissonMetric (B y) x i j)

def MotionStep : Prop :=
    let h₆ : 1 < ((6:ℕ):ℝ) := by norm_num
    let h₅ : 1 < ((5:ℕ):ℝ) := by norm_num
    let h₄ : 1 < ((4:ℕ):ℝ) := by norm_num
    let b₆ : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    let b₅ : 1 < ((5:ℕ):ℝ)-1 := by norm_num
    let b₄ : 1 < ((4:ℕ):ℝ)-1 := by norm_num
    let hs : 3/2 < ((6:ℕ):ℝ)-1 := by norm_num
    ∃ u ∈ 𝓝 (0 : StateAt h₆), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ z ∈ u,
        SmoothRoot (n:=3) b₆ (by norm_num) ⟨e,he⟩ z →
        SmoothRoot (n:=3) b₅ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₅ (by norm_num) z) →
        SmoothRoot (n:=3) b₄ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₄ (by norm_num) z) →
        SimpleMirror (n:=3) b₆ (by norm_num) ⟨e,he⟩ z →
        SimpleMirror (n:=3) b₅ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₅ (by norm_num) z) →
        SimpleMirror (n:=3) b₄ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₄ (by norm_num) z) →
        InverseGain h₆ h₅ (by norm_num) (fderiv ℝ (thinResidual (n:=3) b₅ (by norm_num) ⟨e,he⟩)
          (lowerState h₆ h₅ (by norm_num) z)) →
        InverseGain h₅ h₄ (by norm_num) (fderiv ℝ (thinResidual (n:=3) b₄ (by norm_num) ⟨e,he⟩)
          (lowerState h₆ h₄ (by norm_num) z)) →
        CompatibleGravity (n:=3) (m:=3) b₆ b₅ (by norm_num) (by norm_num) (by norm_num) ⟨e,he⟩
          (referenceInput b₆ + changeShape b₆ (positionPart h₆ z)) →
        CompatibleGravity (n:=3) (m:=3) b₅ b₄ (by norm_num) (by norm_num) (by norm_num) ⟨e,he⟩
          (referenceInput b₅ + changeShape b₅ (positionPart h₅ (lowerState h₆ h₅ (by norm_num) z))) →
        ∀ W, BaselineChart W → EqOn W (vectorValue h₆ (positionPart h₆ z)) (closedRegion 2) →
          NewtonSmooth e z.2 W → (∀ x, W (verticalFlip x) = verticalFlip (W x)) →
          FieldAt h₅ (by norm_num) e W (lowerState h₆ h₅ (by norm_num) z) →
          FieldAt h₄ (by norm_num) e W (lowerState h₆ h₄ (by norm_num) z) →
          StateAgreement h₆ h₄ (by norm_num) hs (by norm_num) e W z →
          StateAgreement h₅ h₄ (by norm_num) (by norm_num) (by norm_num) e W
            (lowerState h₆ h₅ (by norm_num) z) →
          ∀ v φ, SolvedTube hs 8 e ((0:ℝ),z) (stateChart h₆ W z) Prod.fst
            (fun y => y.2.2) v φ →
            NewtonValues h₆ e z (mirrorNewton (n:=3) b₆ (by norm_num) ⟨e,he⟩) →
            NewtonValues h₅ e (lowerState h₆ h₅ (by norm_num) z)
              (mirrorNewton (n:=3) b₅ (by norm_num) ⟨e,he⟩) →
            NewtonValues h₄ e (lowerState h₆ h₄ (by norm_num) z)
              (mirrorNewton (n:=3) b₄ (by norm_num) ⟨e,he⟩) →
            RootRegularity h₆ e z W
              (fun y => branchMetric hs 8 (v y) (φ y))

theorem state_certificate (step : MotionStep) : StationaryDustTorus := by
  let h : 1 < ((6:ℕ):ℝ) := by norm_num
  obtain ⟨u,hu,hs⟩ := step
  obtain ⟨t,ht,_,hm⟩ := state_match_near (by norm_num) h
  obtain ⟨u',hu',hval⟩ := newton_values_near (k:=h) (n:=3) (by norm_num) (by norm_num) (by norm_num)
  let k₅ : 1 < ((5:ℕ):ℝ) := by norm_num
  let k₄ : 1 < ((4:ℕ):ℝ) := by norm_num
  obtain ⟨A,hA,hv5⟩ := newton_values_near (k:=k₅) (n:=3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hv4⟩ := newton_values_near (k:=k₄) (n:=3) (by norm_num) (by norm_num) (by norm_num)
  have hA' := (lower_tendsto h k₅ (by norm_num)).eventually (eventually_mem_set.mpr hA)
  have hB' := (lower_tendsto h k₄ (by norm_num)).eventually (eventually_mem_set.mpr hB)
  obtain ⟨e,⟨he,z,⟨zu,zt,zu',za,zb⟩,a,b,c,d,f,g,i,j,k,l,W,hw,ha,hn,hr,⟨v,φ,hv⟩,h₅,h₄⟩,hs',hval',v5,v4⟩ :=
    ((field_branch_at _ (inter_mem hu (inter_mem ht (inter_mem hu' (inter_mem hA' hB'))))).and
      (hs.and (hval.and (hv5.and hv4)))).exists
  have ha' : EqOn W (vectorValue k₅ (positionPart k₅ (lowerState h k₅ (by norm_num) z)))
      (closedRegion 2) := by
    intro p hp
    rw [lower_position,lowerVector_value _ _ _ _ hp,ha hp]
  have hnv := hval' he z zu' d
  have hreg := hs' he z zu a b c d f g i j k l W hw ha hn hr h₅ h₄
    (state_compatibility _ _ _ _ (by norm_num) (by norm_num) he ha hn.2.2.2.1)
    (state_compatibility _ _ _ _ (by norm_num) (by norm_num) he ha' b.1.2.2.1) v φ hv hnv
    (v5 he _ za f) (v4 he _ zb g)
  obtain ⟨M,hd,h0,hgood⟩ := hv.motion_response he hw hr hn.2.2.2.1 (by norm_num) ⟨6,rfl⟩ ha
    (N := mirrorNewton (n:=3) (show 1 < ((6:ℕ):ℝ)-1 by norm_num) (by norm_num) ⟨e,he⟩)
    ⟨hv.state_family he hw hn.2.2.2.1 (by norm_num) ⟨6,rfl⟩ ha,
      hv.newton_slice he hw hr hn.2.2.2.1 (by norm_num) ⟨6,rfl⟩ ha hnv,hreg⟩
  refine hv.finish_disk he contDiffAt_snd.snd hn.2.2.2.1 d.2.1 d.2.2 ⟨M,hd,h0,?_⟩
  filter_upwards [hm z zt W ha,hgood] with y hy hg
  intro hp hM
  obtain ⟨hx,hu',hv'⟩ := hg hp hM
  exact ⟨hy hx,hu',hv'⟩

end Dust.Spectral.Spatial
