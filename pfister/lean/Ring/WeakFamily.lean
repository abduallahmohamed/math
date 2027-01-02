import Ring.WeakShape
import Ring.WeakTransfer
import Ring.WeakIntegral

open Classical Set Metric Dust.Finite MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 900000
variable {r : ℝ}

def weightStep (hr : 1 < r-1) : ForceParam →ₗ[ℝ] (Plane → ℝ) where
  toFun x p := if xy p ∈ closedRegion (3/2) then realAt hr p x.2 else 0
  map_add' := by intros; ext p; by_cases h : xy p ∈ closedRegion (3/2) <;> simp [h]
  map_smul' := by intros; ext p; by_cases h : xy p ∈ closedRegion (3/2) <;> simp [h]

lemma weight_eq {hr : 1 < r-1} {x : ForceParam} {w : XY → ℝ}
    (hw : Represents hr x.2 w) (p : Plane) :
    weightStep hr x p = (closedRegion (3/2)).indicator w (xy p) := by
  have h : realAt hr p x.2 = w (xy p) := congrArg Complex.re (hw p)
  simp [weightStep,indicator,h]

def weightCap (hr : 1 < r-1) (A : ℝ) := ‖sobolevEmbed hr‖ * max 1 A

lemma cap_nonneg (hr : 1 < r-1) (A : ℝ) : 0 ≤ weightCap hr A := by
  unfold weightCap; positivity

lemma weight_le (hr : 1 < r-1) (A : ℝ) (x : ForceParam) (hx : ‖x.2‖ ≤ max 1 A)
    (p : Plane) : ‖weightStep hr x p‖ ≤ weightCap hr A := by
  by_cases hp : xy p ∈ closedRegion (3/2)
  · simp only [weightStep,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hp]
    change ‖(sobolevEmbed hr x.2 p).re‖ ≤ _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (((sobolevEmbed hr x.2).norm_coe_le_norm _).trans
      (((sobolevEmbed hr).le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))))
  simpa [weightStep,hp] using cap_nonneg hr A

def zeroBase (hr : 1 < r-1) (A : ℝ) : Base 0 3 (1/2) (weightCap hr A) where
  X := id
  w := 0
  hx := measurable_id
  hw := measurable_zero
  wb := fun _ _ => by simpa using cap_nonneg hr A
  radii := by intros; norm_num
  stretch := by intros; norm_num

def motionBound (hr : 1 < r-1) := (uniform_motion (motionAt hr) (motion_smooth hr)).choose

lemma motion_spec (hr : 1 < r-1) :
    0 < motionBound hr ∧ ∀ x : ForceParam, ‖x‖ ≤ 1 →
      (∀ p ∈ ball 0 3, ‖motionAt hr p x‖ ≤ motionBound hr) ∧
      (∀ p ∈ ball 0 3, ∀ q ∈ ball 0 3, ‖motionAt hr p x - motionAt hr q x‖ ≤
        motionBound hr*‖p-q‖) :=
  (uniform_motion (motionAt hr) (motion_smooth hr)).choose_spec

def weakFamily (hr : 1 < r-1) (A : ℝ) : Family ForceParam 3 (motionBound hr) (weightCap hr A) where
  V := { toFun := fun x p => motionAt hr p x
         map_add' := by intros; ext1; simp
         map_smul' := by intros; ext1; simp }
  g := weightStep hr
  hv := fun x => (motion_smooth hr x).continuous.measurable
  hg := by
    intro x
    exact Measurable.ite ((measurableSet_closedRegion (3/2)).preimage xy.continuous.measurable)
      (Complex.continuous_re.comp (sobolevEmbed hr x.2).continuous).measurable measurable_const
  vb := fun x hx p hp => (PiLp.norm_apply_le (motionAt hr p x) 0).trans
    (((motion_spec hr).2 x hx).1 p hp)
  lip := fun x hx => ((motion_spec hr).2 x hx).2
  gb := fun x hx p _ => weight_le hr A x (((norm_snd_le x).trans hx).trans (le_max_left _ _)) p

end Dust.Spectral
