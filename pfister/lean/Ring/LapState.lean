import Ring.LapRestrict
noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a b s r : ℝ} {U : XY → XY}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

lemma lap_mirror {hr : 1 < r} {hb : 1 < b} {V : DiskVector hr} {W : DiskVector hb}
    (k : ℕ) (hf : ContDiff ℝ (↑(2*k+2 : ℕ)) U)
    (hv : Reflection hr V) (he : EqOn U (vectorValue hr V) (closedRegion 2))
    (hw : EqOn (labelPair k U) (vectorValue hb W) (closedRegion 2)) : Reflection hb W := by
  have hy {x : XY} (hx : x ∈ closedRegion 2) : (x.1,-x.2) ∈ closedRegion 2 := by
    simpa [closedRegion] using hx
  have hm (x : XY) (hx : x ∈ closedRegion 2) : U (x.1,-x.2) = ((U x).1,-(U x).2) := by
    rw [he hx,he (hy hx),hv x hx]
  intro x hx
  rw [← hw (hy hx),← hw hx,labelPair_reflection k hf hm x hx]

def LapState (h : 1 < b) (k : ℕ) (U : XY → XY) (z : motionGraph h × ℝ) : Prop :=
  z.2 = 0 ∧ EqOn (labelPair k U) (vectorValue h z.1.val.1) (closedRegion 2) ∧
    EqOn (labelPair k (arcSecond U)) (vectorValue h z.1.val.2) (closedRegion 2)

theorem lap_state (k : ℕ) {hr : 1 < r} (hr' : 1 < r-2) (z : motionGraph hr)
    (he : ExtendedMotion hr (vectorValue hr z.val.1) U)
    {hs : 1 < s} (hp : PlanePair hs U) (hq : PlanePair hs (arcSecond U))
    (hb : 1 < b-2) (hl : b+2*k ≤ s) :
    let h : 1 < b := by linarith
    ∃! w, LapState h k U w := by
  intro h
  have hn : 1 < s-((2*k+2 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨V,hV⟩ := lap_restrict k h hl hp
  obtain ⟨W,hW⟩ := lap_restrict k h hl hq
  have hf := plane_pair_finite hp _ hn
  have hg := plane_pair_finite hq _ hn
  have hv := lap_mirror k hf z.property.1 he.1 hV
  have hw := lap_mirror k hg z.property.2.1 (extended_accel_disk hr' z he) hW
  have hm := graph_converse_labelPair hb k hf hv hw (fun _ hx => hV hx) (fun _ hx => hW hx)
  refine ⟨(⟨(V,W),hm⟩,0),⟨rfl,hV,hW⟩,?_⟩
  intro w h₁
  have e₁ : w.1.val.1 = V := vectorValue_ext (h₁.2.1.symm.trans hV)
  have e₂ : w.1.val.2 = W := vectorValue_ext (h₁.2.2.symm.trans hW)
  exact Prod.ext (Subtype.ext (Prod.ext e₁ e₂)) h₁.1

theorem lap_state_gain (k : ℕ) {hr : 1 < r} (z : motionGraph hr)
    (he : ExtendedMotion hr (vectorValue hr z.val.1) U)
    {hs : 1 < s} (hp : PlanePair hs U) (hq : PlanePair hs (arcSecond U))
    {ha : 1 < a} {hb : 1 < b} {l : b ≤ a} (hl : 1 < s-2*k-2)
    {D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)}
    (hg : InverseGain ha hb l D) (w : motionGraph hb × ℝ) (hw : LapState hb k U w)
    (hy : diskResult hb (D w).1 ∈ range (lowerVector ha hb l)) :
    let h : 1 < a+2*k := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
    PlanePair h U ∧ PlanePair h (arcSecond U) := by
  have hf := plane_pair_finite hp (2*k+2) (by push_cast; linarith)
  apply motion_gain k hg hl hp hq he.2.2.1 he.2.2.2.1.2 he.2.2.2.2.2 w _ _ hy
  · intro x hx
    exact hw.2.1 ((arc_disk (by norm_num)).mpr hx.le)
  · intro x hx
    rw [← labelPair_turn k hf]
    exact hw.2.2 ((arc_disk (by norm_num)).mpr hx.le)
end Dust.Spectral
