import Ring.PlaneTurn
import Ring.TurnIsometry
import Ring.WeakOrbit

noncomputable section
open Dust.Clock Dust.Finite
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 900000

def diskTurn (h : 1 < a) (θ : ℝ) : DiskH h →L[ℝ] DiskH h :=
  (restrictH h).comp ((planeTurn (turnIsometry θ)).comp (extendH h))

lemma diskValue_ext {h : 1 < a} {v w : DiskH h}
    (he : ∀ x ∈ closedRegion 2, diskValue h v x = diskValue h w x) : v = w := by
  have he' := (restrict_iff h v.val w.val).mpr he
  change restrictH h (extendH h v) = restrictH h (extendH h w) at he'
  rwa [restrict_extend,restrict_extend] at he'

lemma diskTurn_coord (h : 1 < a) (θ : ℝ) (v : DiskH h) (x : XY)
    (hx : x ∈ closedRegion 2) :
    diskValue h (diskTurn h θ v) x =
      (sobolevEmbed h (extendH h v) (turnIsometry θ (Finite.xy.symm x))).re := by
  have hr : planeTurn (turnIsometry θ) (extendH h v) ∈ realPlane h := by
    intro p
    rw [planeTurn_apply]
    exact v.val.property _
  change diskValue h (restrictH h (planeTurn (turnIsometry θ) (extendH h v))) x = _
  rw [restrict_value h hr hx]
  change (sobolevEmbed h (planeTurn (turnIsometry θ) (extendH h v)) (Finite.xy.symm x)).re = _
  rw [planeTurn_apply]

theorem diskTurn_value (h : 1 < a) (θ : ℝ) (v : DiskH h) (x : XY)
    (hx : x ∈ closedRegion 2) :
    diskValue h (diskTurn h θ v) x = diskValue h v (turnXY θ x) := by
  rw [diskTurn_coord h θ v x hx]
  have he : turnIsometry θ (Finite.xy.symm x) = Finite.xy.symm (turnXY θ x) := by
    apply Finite.xy.injective
    rw [xy_turnIsometry,Finite.xy.apply_symm_apply,Finite.xy.apply_symm_apply]
  rw [he]
  rfl

theorem diskTurn_zero (h : 1 < a) (v : DiskH h) : diskTurn h 0 v = v := by
  apply diskValue_ext
  intro x hx
  rw [diskTurn_coord h 0 v x hx,turnIsometry_zero]
  rfl

lemma diskTurn_inside (θ : ℝ) {x : XY} (hx : x ∈ closedRegion 2) :
    turnXY θ x ∈ closedRegion 2 := by
  change x.1^2+x.2^2 ≤ (2:ℝ)^2 at hx
  change (turnXY θ x).1^2+(turnXY θ x).2^2 ≤ (2:ℝ)^2
  have he : (turnXY θ x).1^2+(turnXY θ x).2^2 = x.1^2+x.2^2 := by
    have hq (p : XY) : rad p ^ 2 = p.1^2+p.2^2 := Real.sq_sqrt (by positivity)
    rw [← hq, ← hq x, rad_turnXY]
  rwa [he]

theorem diskTurn_add (h : 1 < a) (θ φ : ℝ) (v : DiskH h) :
    diskTurn h (θ+φ) v = diskTurn h θ (diskTurn h φ v) := by
  apply diskValue_ext
  intro x hx
  rw [diskTurn_coord h (θ+φ) v x hx,diskTurn_value h θ _ x hx,
    diskTurn_coord h φ _ _ (diskTurn_inside θ hx),add_comm θ φ,turnIsometry_add]
  have he : turnIsometry θ (Finite.xy.symm x) = Finite.xy.symm (turnXY θ x) := by
    apply Finite.xy.injective
    rw [xy_turnIsometry,Finite.xy.apply_symm_apply,Finite.xy.apply_symm_apply]
  rw [he]

theorem diskTurn_norm (h : 1 < a) (θ : ℝ) (v : DiskH h) :
    ‖diskTurn h θ v‖ = ‖v‖ := by
  have hb (t : ℝ) (w : DiskH h) : ‖diskTurn h t w‖ ≤ ‖w‖ := by
    exact (restrictH_bound h (planeTurn (turnIsometry t) (extendH h w))).trans
      ((planeTurn_norm _ _).trans (extendH_norm h w)).le
  apply le_antisymm (hb θ v)
  have he := hb (-θ) (diskTurn h θ v)
  rwa [← diskTurn_add,neg_add_cancel,diskTurn_zero] at he

theorem diskTurn_continuous (h : 1 < a) (v : DiskH h) :
    Continuous (fun θ => diskTurn h θ v) := by
  let L : closedRegion 2 → DiskH h →L[ℝ] ℝ :=
    fun x => (realAt h (Finite.xy.symm x.val)).comp (extendH h)
  apply weak_orbit L
  · intro w hw
    apply diskValue_ext
    intro x hx
    rw [show diskValue h w x = 0 from hw ⟨x,hx⟩]
    simp [diskValue]
  · intro θ
    rw [diskTurn_norm,diskTurn_norm]
  · intro x
    change Continuous (fun θ => diskValue h (diskTurn h θ v) x.val)
    simp_rw [fun θ => diskTurn_coord h θ v x.val x.property]
    exact Complex.continuous_re.comp
      ((sobolevEmbed h (extendH h v)).continuous.comp (turnIsometry_continuous _))

end Dust.Spectral
