import Ring.ChordRoot
import Ring.MoveDet
import Ring.SpaceMove
import Ring.PairOperator
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff BoundedContinuousFunction
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def movingDensity (L : SpaceChange E) (v : E) (b : spatialAmp) (y : Space) :=
  let p := Function.invFun (movedPoint L v) y
  massWeight p * b p

def movingPotential (L : SpaceChange E) (v : E) (b : spatialAmp) : spatialAmp :=
  pairOp (by decide : 1 ≤ 2) (invChord L v * sourcePull (moveDet L v * b))

def movingFlux (L : SpaceChange E) (k : Fin 3) (v : E) (b : spatialAmp) : spatialAmp :=
  pairOp (by decide : 2 ≤ 2)
    (movedChord L v k * (invChord L v)^3 * sourcePull (moveDet L v * b))

theorem movingPotential_smooth (L : SpaceChange E) (b : spatialAmp) :
    ContDiffAt ℝ ∞ (fun p : E × spatialAmp => movingPotential L p.1 p.2) (0,b) := by
  have hi : ContDiffAt ℝ ∞ (fun p : E × spatialAmp => invChord L p.1) (0,b) :=
    (invChord_smooth L).comp (f:=Prod.fst) (g:=invChord L) (0,b) contDiffAt_fst
  have hd := moveDet_smooth L
  unfold movingPotential
  fun_prop

theorem movingFlux_smooth (L : SpaceChange E) (k : Fin 3) (b : spatialAmp) :
    ContDiffAt ℝ ∞ (fun p : E × spatialAmp => movingFlux L k p.1 p.2) (0,b) := by
  have hi : ContDiffAt ℝ ∞ (fun p : E × spatialAmp => invChord L p.1) (0,b) :=
    (invChord_smooth L).comp (f:=Prod.fst) (g:=invChord L) (0,b) contDiffAt_fst
  have hd := moveDet_smooth L
  have hc : ContDiff ℝ ∞ (fun v => movedChord L v k) := chord_smooth L k
  unfold movingFlux
  fun_prop

theorem movingDensity_apply (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ (b : spatialAmp) (x : Space),
      movingDensity L v b (movedPoint L v x) = massWeight x * b x := by
  filter_upwards [moved_regular L] with v hv
  intro b x
  simp only [movingDensity,Function.leftInverse_invFun hv.1.injective x]


theorem moving_pair_eq (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ {n : ℕ} (hn : n ≤ 2) (K : Space → ℝ) (A : pairAmp),
      (∀ p : movingPair, (radial p.2.val)⁻¹ ^ n * A p = K (chordVector L v p)) →
      ∀ (b : spatialAmp) (x : Space),
        pairOp hn (A * sourcePull (moveDet L v * b)) x =
        (1 + radial x)^n * ∫ y, K (movedPoint L v x - y) * movingDensity L v b y := by
  filter_upwards [moved_integral L,movingDensity_apply L] with v hv hd
  intro n hn K A h b x
  rw [pairOp_apply,pairIntegral,hv (fun y => K (movedPoint L v x - y) * movingDensity L v b y),
    ← integral_sub_left_eq_self (fun y => (fderiv ℝ (movedPoint L v) y).det *
      (K (movedPoint L v x - movedPoint L v y) * movingDensity L v b (movedPoint L v y))) volume x]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume (0 : Space)] with z hz
  let p : movingPair := (x,⟨z,hz⟩)
  rw [pairDensity,pairValue,dite_eq_right hz,hd]
  change (radial z)⁻¹ ^ n * massWeight (x-z) *
    (A p * (moveDet L v (x-z) * b (x-z))) =
    (fderiv ℝ (movedPoint L v) (x-z)).det * (K (chordVector L v p) * _)
  rw [← h,moveDet_apply]
  change (radial z)⁻¹ ^ n * _ * _ = _ * ((radial z)⁻¹ ^ n * A p * _)
  ring


theorem movingPotential_eq (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ (b : spatialAmp) (x : Space),
      movingPotential L v b x =
        (1 + radial x) * rawPotential (movingDensity L v b) (movedPoint L v x) := by
  filter_upwards [moving_pair_eq L,invChord_apply L] with v hv hi
  have he (p : movingPair) :
      (radial p.2.val)⁻¹ ^ 1 * invChord L v p = gravKernel (chordVector L v p) := by
    rw [hi,pow_one,gravKernel,div_eq_mul_inv,← mul_assoc,
      inv_mul_cancel₀ (radial_pos_ne p.2.property).ne',one_mul]
  intro b x
  exact (hv (by decide : 1 ≤ 2) gravKernel _ he b x).trans (by rw [pow_one]; rfl)

theorem movingFlux_eq (L : SpaceChange E) :
    ∀ᶠ v in 𝓝 (0:E), ∀ (k : Fin 3) (b : spatialAmp) (x : Space),
      movingFlux L k v b x =
        (1 + radial x)^2 * ∫ y, fluxKernel k (movedPoint L v x - y) * movingDensity L v b y := by
  filter_upwards [moving_pair_eq L,invChord_apply L] with v hv hi
  intro k
  apply hv le_rfl (fluxKernel k) (movedChord L v k * (invChord L v)^3)
  intro p
  rw [mul_apply,pow_apply,hi,movedChord_apply]
  change (radial p.2.val)⁻¹ ^ 2 * (chordVector L v p k / radial p.2.val *
    (radial p.2.val / radial (chordVector L v p))^3) = _
  have hz := radial_pos_ne p.2.property
  rw [fluxKernel,div_pow,div_eq_mul_inv (chordVector L v p k) ((radial (chordVector L v p))^3),
    div_eq_mul_inv _ ((radial (chordVector L v p))^3)]
  field_simp

end Dust.Spectral
