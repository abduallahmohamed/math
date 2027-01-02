import Ring.ModelEstimates
import Ring.FreeForceCertificate
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

theorem free_force_step : FreeForceStep := by
  unfold FreeForceStep
  intro h₆ h₅ h₄ b₆ b₅ b₄ hs
  refine ⟨Set.univ,Filter.univ_mem,Eventually.of_forall ?_⟩
  intro e he z zu a b c d f g i j k l W hw ha hn hr F G A B v φ hv n₆ n₅ n₄
    z₅ z₄ s₅ s₄ v₅ φ₅ v₄ φ₄ hv₅ hv₄ M N P hM hN hP
  exact model_estimates (bs := b₆) (ba := b₅) (bb := b₄)
    (k := h₆) (i := h₅) (j := h₄) (l := by norm_num) (m := by norm_num)
    (hs := hs) (ha' := s₅) (hb' := s₄) (z := z) (ε := e) (Y := W)
    (by norm_num) (by norm_num) (by norm_num) ⟨6,rfl⟩ he hw ha hn.2.2.2.1 A hv hv₅ hv₄ hN hP

theorem stationary_dust_torus : Dust.StationaryDustTorus :=
  free_force_certificate free_force_step

end Dust.Spectral.Spatial
