import Ring.ShiftOrders
import Ring.ShiftDensity
import Ring.SmoothBranch
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

theorem shiftDensity_smooth (h : 1 < a) : ContDiff ℝ ∞ (shiftDensity h) := by
  have he {s : ℝ} (hs : 1 < s) (p : Plane) :
      sobolevEmbed hs (diskDensity hs).val.val p = (density (Finite.xy p) : ℂ) := by
    rw [← diskDensity_eq hs]
    exact realPlane_rep hs (diskDensity hs).val p
  apply contDiff_infty.mpr
  intro k
  have hr : 1 < a + (k:ℝ) := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have hp : ContDiff ℝ k (weightProject h) := ContinuousLinearMap.contDiff (F := WeightH h) _
  exact hp.comp (planeShift_orders k hr h le_rfl
    (diskDensity hr).val.val (diskDensity h).val.val fun p => (he hr p).trans (he h p).symm)

variable {r : ℝ}
theorem shift_scalar_orders (h : 1 < a) (hr : 1 < r) (k : ℕ) (hl : a+k ≤ r) {f : XY → ℝ} (hf : PlaneValue hr f) :
    ∃ V : XY → DiskH h, ContDiff ℝ k V ∧
      ∀ v x : XY, x ∈ closedRegion 2 → diskValue h (V v) x = f (x+v) := by
  obtain ⟨x,hx⟩ := hf
  have ha : a ≤ r := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
  let w := (inclusion ha (x,0)).1
  have hw (p : XY) : sobolevEmbed h w (Finite.xy.symm p) = (f p : ℂ) :=
    (lower_embed h hr ha (x,0) _).trans (hx p)
  have hd := planeShift_orders k hr h hl x w (fun p => (lower_embed h hr ha (x,0) p).symm)
  refine ⟨fun v => restrictH h (planeShift (Finite.xy.symm v) w),
    (restrictH h).contDiff.comp (hd.comp Finite.xy.symm.contDiff),?_⟩
  intro v x hx
  have he (p : XY) : sobolevEmbed h (planeShift (Finite.xy.symm v) w) (Finite.xy.symm p) =
      (f (p+v) : ℂ) := by rw [planeShift_apply,← map_add,hw]
  have hr : planeShift (Finite.xy.symm v) w ∈ realPlane h := by
    intro p
    have hh := he (Finite.xy p)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hh
    rw [hh,Complex.ofReal_im]
  rw [restrict_value h hr hx]
  exact congrArg Complex.re (he x)

theorem shift_shape_orders (h : 1 < a) (hr : 1 < r) (k : ℕ) (hl : a+k ≤ r) {U : XY → XY} (hu : PlanePair hr U)
    (u : DiskVector h) (he : EqOn U (vectorValue h u) (closedRegion 2)) :
    ∃ V : XY → DiskVector h, ContDiff ℝ k V ∧ V 0 = u ∧
      ∀ v x : XY, x ∈ closedRegion 2 → deform (vectorValue h (V v)) x = deform U (x+v) := by
  obtain ⟨A,ha,ea⟩ := shift_scalar_orders h hr k hl hu.1
  obtain ⟨B,hb,eb⟩ := shift_scalar_orders h hr k hl hu.2
  let c := (smooth_disk h (contDiff_const (c := (1:ℝ)))).choose
  have hc : ∀ x ∈ closedRegion 2, diskValue h c x = 1 :=
    (smooth_disk h (contDiff_const (c := (1:ℝ)))).choose_spec
  let V := fun v : XY => (v.1 • c + A v,v.2 • c + B v)
  have hv (v x : XY) (hx : x ∈ closedRegion 2) : vectorValue h (V v) x = v + U (x+v) := by
    have hh := hc x hx
    unfold diskValue at hh
    apply Prod.ext
    · have hh' := ea v x hx
      unfold diskValue at hh'
      simp [vectorValue,V,diskValue,hh,hh']
    · have hh' := eb v x hx
      unfold diskValue at hh'
      simp [vectorValue,V,diskValue,hh,hh']
  refine ⟨V, ((contDiff_fst.smul contDiff_const).add ha).prodMk
    ((contDiff_snd.smul contDiff_const).add hb), vectorValue_ext ?_,?_⟩
  · intro x hx
    simpa [he hx] using hv 0 x hx
  · intro v x hx
    rw [deform,hv v x hx,deform,add_assoc]
end Dust.Spectral
