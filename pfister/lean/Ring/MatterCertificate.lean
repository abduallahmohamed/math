import Ring.MatterShifts
import Ring.BootstrapCertificate
import Ring.RootShifts
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

def MatterStep : Prop :=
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
            let z₅ := lowerState h₆ h₅ (by norm_num) z
            let z₄ := lowerState h₆ h₄ (by norm_num) z
            let s₅ : 3/2 < ((5:ℕ):ℝ)-1 := by norm_num
            let s₄ : 3/2 < ((4:ℕ):ℝ)-1 := by norm_num
            ∀ v₅ φ₅ v₄ φ₄,
            SolvedTube s₅ 8 e ((0:ℝ),z₅) (stateChart h₅ W z₅) Prod.fst (fun y => y.2.2) v₅ φ₅ →
            SolvedTube s₄ 8 e ((0:ℝ),z₄) (stateChart h₄ W z₄) Prod.fst (fun y => y.2.2) v₄ φ₄ →
            ∀ M N P,
              SimpleMotionMap h₆ e W z (fun y => branchMetric hs 8 (v y) (φ y)) M →
              SimpleMotionMap h₅ e W z₅ (fun y => branchMetric s₅ 8 (v₅ y) (φ₅ y)) N →
              SimpleMotionMap h₄ e W z₄ (fun y => branchMetric s₄ 8 (v₄ y) (φ₄ y)) P →
              MatterShifts h₆ h₅ h₄ (by norm_num) (by norm_num) e W z
                (fun y => branchMetric hs 8 (v y) (φ y)) N P


theorem matter_certificate (step : MatterStep) : StationaryDustTorus := by
  apply bootstrap_certificate
  unfold BootstrapStep
  intro h₆ h₅ h₄ b₆ b₅ b₄ hs
  obtain ⟨u,hu,hs'⟩ := step
  refine ⟨u,hu,?_⟩
  filter_upwards [hs'] with e est
  intro he z zu a b c d f g i j k l W hw ha hn hr F G A B v φ hv n₆ n₅ n₄
  have hest := est he z zu a b c d f g i j k l W hw ha hn hr F G A B v φ hv n₆ n₅ n₄
  intro z₅ z₄ s₅ s₄ v₅ φ₅ v₄ φ₄ hv₅ hv₄ M N P hM hN hP
  exact root_shifts_reduce (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ha hv (matter_shifts_reduce (by norm_num) hv (hest v₅ φ₅ v₄ φ₄ hv₅ hv₄ M N P hM hN hP))

end Dust.Spectral.Spatial
