import Ring.RevolveBox
import Ring.RevolveVariation

noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {ε : ℝ} {W Y : XY → XY}

private lemma undo_outer (hy : BaselineChart Y) (z : XY) (hz : 3 < rad z) :
    undo Y z = z := by
  have h : deform Y z = z := by simp [deform,hy.outside z hz]
  simpa only [h] using hy.small.left z

/-- Displacement from a fixed reference tube is linear in the planar change. -/
theorem tube_relative (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (W : XY → XY) (p : Space) :
    revolve ε (deform W) (revolve ε (undo Y) p) - p =
      variation ε (W-Y) (revolve ε (undo Y) p) := by
  have h : deform W = deform Y + (W-Y) := by
    funext z
    simp only [Pi.add_apply,Pi.sub_apply,deform]
    abel
  rw [h,revolve_add,Pi.add_apply,revolve_left he hy.small.right (undo_outer hy) p]
  abel

private lemma tube_unit (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (p : Space) :
    let q := revolve ε (undo Y) p
    sectionAt ε q = undo Y (sectionAt ε p) ∧
    q 0 / cylR q = p 0 / cylR p ∧ q 1 / cylR q = p 1 / cylR p := by
  dsimp only
  by_cases h : 3 < rad (sectionAt ε p)
  · rw [revolve_fixed he.1 (undo_outer hy _ h),undo_outer hy _ h]
    exact ⟨rfl,rfl,rfl⟩
  let a := sectionAt ε p
  have hx : 0 < 1 + ε * a.1 := scaled_positive he (le_of_not_gt h)
  have hb := scaled_positive he (inside_of_fixed hy.small.right.injective
    (undo_outer hy) (le_of_not_gt h))
  obtain ⟨θ,hθ⟩ := section_cylinder he.1 p
  have eq := revolve_cylinder he.1 (undo Y) a hx θ
  change cylinder ![1 + ε * a.1, ε * a.2] θ = p at hθ
  rw [hθ] at eq
  change 0 < 1 + ε * (undo Y a).1 at hb
  rw [eq,sectionAt_cylinder he.1 _ hb,cylR_cylinder hb.le]
  refine ⟨rfl,?_⟩
  have h0 := congrFun hθ 0
  have h1 := congrFun hθ 1
  have hr : cylR p = 1 + ε * a.1 := (section_radius he.1 p).symm
  rw [hr,← h0,← h1]
  simp [cylinder,hx.ne',hb.ne']

/-- The first two components use the horizontal unit vector at the reference
point. On the axis both horizontal components vanish. -/
theorem tube_relative_formula (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (W : XY → XY) (p : Space) :
    revolve ε (deform W) (revolve ε (undo Y) p) - p =
      let v := (W-Y) (undo Y (sectionAt ε p))
      ![ε * v.1 * (p 0 / cylR p), ε * v.1 * (p 1 / cylR p), ε * v.2] := by
  obtain ⟨ha,h0,h1⟩ := tube_unit he hy p
  rw [tube_relative he hy,← ha,← h0,← h1]
  ext i
  fin_cases i <;> simp [variation] <;> ring

theorem tube_relative_outside (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hw : ∀ z, 3 < rad z → W z = 0) {p : Space} (hp : p ∉ fixedBox) :
    revolve ε (deform W) (revolve ε (undo Y) p) - p = 0 := by
  have ho : ∀ z, 3 < rad z → deform W z = z := by
    intro z hz
    simp [deform,hw z hz]
  rw [revolve_outside he (undo_outer hy) hp,revolve_outside he ho hp,sub_self]

end Dust.Spectral
