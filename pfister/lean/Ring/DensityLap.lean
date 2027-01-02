import Ring.AllShift
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

lemma jetLap_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {Y : XY → E} (hy : ContDiffAt ℝ 2 Y 0) :
    jetLap (L ∘ Y) = L (jetLap Y) := by
  unfold jetLap
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := shift_remainder hy (G:=⇑L) L.contDiff.contDiffAt (Finite.xy (axes i)) (Finite.xy (axes i))
  have he : fderiv ℝ L = Function.const E L := funext fun _ => L.fderiv
  rw [he,fderiv_const] at ht
  exact sub_eq_zero.mp ht

lemma jetLap_lift {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : F →L[ℝ] V) (L : E →L[ℝ] V) {X : XY → E} {Y : XY → F}
    (hx : ContDiffAt ℝ 2 X 0) (hy : ContDiffAt ℝ 2 Y 0)
    (he : P ∘ Y =ᶠ[𝓝 (0:XY)] L ∘ X) :
    P (jetLap Y) ∈ range L := by
  refine ⟨jetLap X,?_⟩
  rw [← jetLap_linear L hx,← jetLap_linear P hy]
  unfold jetLap
  rw [(he.fderiv (𝕜:=ℝ)).fderiv_eq]

theorem density_lap (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    {Y : XY → DiskInput bb} (hy : ContDiffAt ℝ 2 Y 0)
    (hw : ∀ᶠ v in 𝓝 (0:XY), ∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) :
    (0,(diskArgs bb (jetLap Y)).2) ∈ range (lowerInput ba bb h) := by
  let P : DiskInput bb →L[ℝ] DiskInput bb :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let X : XY → DiskInput ba := fun v => (0,shiftDensity ba (Finite.xy.symm v))
  have hx : ContDiff ℝ 2 X := contDiff_const.prodMk
    (((shiftDensity_smooth ba).comp Finite.xy.symm.contDiff).of_le (by simp))
  refine jetLap_lift P (lowerInput ba bb h) hx.contDiffAt hy ?_
  have ht : Tendsto Finite.xy.symm (𝓝 0) (𝓝 0) := by
    simpa using Finite.xy.symm.continuous.tendsto 0
  filter_upwards [hw,ht.eventually (shiftDensity_local ba)] with v hv hs
  refine Prod.ext (map_zero (lowerVector (show 1 < a by linarith) (show 1 < b by linarith) h)).symm ?_
  change (diskArgs bb (Y v)).2 = lowerWeight ba bb (by linarith) (shiftDensity ba (Finite.xy.symm v))
  apply weight_ext
  rw [lower_weight_value]
  exact funext fun p => (hv p).trans (by simpa using (hs p).symm)
end Dust.Spectral
