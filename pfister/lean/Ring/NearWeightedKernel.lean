import Ring.MovingNewton
import Ring.NearImplicit

noncomputable section
open MeasureTheory Filter Topology Set Real
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem near_pair_root : ∀ᶠ z in 𝓝 (1 : pairAmp), ContDiffAt ℝ ∞ pair_root.choose z := by
  let F : pairAmp × pairAmp → pairAmp :=
    fun z => (1/2 : ℝ) • (z.2 * z.2 * z.1 - 1)
  obtain ⟨hr,hs,he⟩ := pair_root.choose_spec
  apply Spatial.near_implicit (F := F) _ hs.continuousAt
  · filter_upwards [he,Metric.ball_mem_nhds (1 : pairAmp) zero_lt_one] with A ha hb
    ext p
    have hy := ((A - 1).norm_coe_le_norm p).trans_lt
      (show ‖A - 1‖ < 1 by rw [← dist_eq_norm]; exact hb)
    change ‖A p - 1‖ < 1 at hy
    rw [Real.norm_eq_abs, abs_lt] at hy
    have hp : 0 < A p := by linarith
    change (1/2 : ℝ) * (pair_root.choose A p * pair_root.choose A p * A p - 1) = 0
    rw [ha,← mul_inv,Real.mul_self_sqrt hp.le,inv_mul_cancel₀ hp.ne',sub_self,mul_zero]
  · rw [hr]
    have d := hasFDerivAt_id (𝕜 := ℝ) (1 : pairAmp)
    have h := ((d.mul d).sub_const 1).const_smul (1/2 : ℝ)
    convert h.fderiv using 1
    · congr 1
      ext x p
      simp [F]
    · ext x p
      simp
      ring
  · exact Eventually.of_forall fun z => by unfold F; fun_prop

theorem near_invChord_smooth (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ContDiffAt ℝ ∞ (invChord L) v := by
  have ht : Tendsto (chordNorm L) (𝓝 0) (𝓝 1) := by
    rw [← chordNorm_zero L]
    exact (chordNorm_smooth L).continuous.continuousAt
  filter_upwards [ht.eventually near_pair_root] with v hv
  exact hv.comp v (chordNorm_smooth L).contDiffAt

theorem near_movingPotential_smooth (L : SpaceChange E) (b : spatialAmp) :
    ∀ᶠ z in 𝓝 ((0:E),b), ContDiffAt ℝ ∞ (fun p : E × spatialAmp => movingPotential L p.1 p.2) z := by
  have ht : Tendsto Prod.fst (𝓝 ((0:E),b)) (𝓝 (0:E)) := continuousAt_fst
  filter_upwards [ht.eventually (near_invChord_smooth L)] with z hz
  have hi : ContDiffAt ℝ ∞ (fun p : E × spatialAmp => invChord L p.1) z :=
    hz.comp (f:=Prod.fst) (g:=invChord L) z contDiffAt_fst
  have hd := moveDet_smooth L
  unfold movingPotential
  fun_prop

theorem near_movingFlux_smooth (L : SpaceChange E) (k : Fin 3) (b : spatialAmp) :
    ∀ᶠ z in 𝓝 ((0:E),b), ContDiffAt ℝ ∞ (fun p : E × spatialAmp => movingFlux L k p.1 p.2) z := by
  have ht : Tendsto Prod.fst (𝓝 ((0:E),b)) (𝓝 (0:E)) := continuousAt_fst
  filter_upwards [ht.eventually (near_invChord_smooth L)] with z hz
  have hi : ContDiffAt ℝ ∞ (fun p : E × spatialAmp => invChord L p.1) z :=
    hz.comp (f:=Prod.fst) (g:=invChord L) z contDiffAt_fst
  have hd := moveDet_smooth L
  have hc : ContDiff ℝ ∞ (fun v => movedChord L v k) := chord_smooth L k
  unfold movingFlux
  fun_prop

theorem near_movingNewton_smooth (L : SpaceChange E) (b : spatialAmp) :
    ∀ᶠ z in 𝓝 ((0:E),b), ContDiffAt ℝ ∞ (movingNewton L) z := by
  filter_upwards [near_movingPotential_smooth L b] with z hz
  exact (contDiffAt_const (c := (-1/(4*π) : ℝ))).smul hz

theorem near_movingGradient_smooth (L : SpaceChange E) (k : Fin 3) (b : spatialAmp) :
    ∀ᶠ z in 𝓝 ((0:E),b), ContDiffAt ℝ ∞ (movingGradient L k) z := by
  filter_upwards [near_movingFlux_smooth L k b] with z hz
  exact (contDiffAt_const (c := (1/(4*π) : ℝ))).smul hz

end Dust.Spectral
