import Ring.LapState
noncomputable section
open Dust.Finite Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b s r : ℝ} {U : XY → XY}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

def MotionOrder (s : ℝ) (U : XY → XY) : Prop :=
  ∃ h : 1 < s, PlanePair h U ∧ PlanePair h (arcSecond U)

/-- The outstanding estimate on the differentiated equation, including spin and weight terms. -/
def LapOutput (ha : 1 < a) (hb : 1 < b) (l : b ≤ a)
    (D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)) (U : XY → XY) : Prop :=
  ∀ k : ℕ, 1 ≤ k → MotionOrder (b+2*k) U →
    ∀ w, LapState hb k U w → diskResult hb (D w).1 ∈ range (lowerVector ha hb l)

theorem lap_step {hr : 1 < r} (hr' : 1 < r-2) (z : motionGraph hr)
    (he : ExtendedMotion hr (vectorValue hr z.val.1) U)
    {ha : 1 < a} {hb : 1 < b} {l : b ≤ a} (hb' : 1 < b-2)
    {D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)}
    (hg : InverseGain ha hb l D) (hy : LapOutput ha hb l D U)
    (k : ℕ) (hk : 1 ≤ k) (hp : MotionOrder (b+2*k) U) :
    MotionOrder (a+2*k) U := by
  obtain ⟨hs,hx,hq⟩ := hp
  obtain ⟨w,hw,_⟩ := lap_state k hr' z he hx hq hb' le_rfl
  have hm := hy k hk ⟨hs,hx,hq⟩ w hw
  exact ⟨by linarith [(Nat.cast_nonneg (α:=ℝ) k)],
    lap_state_gain k z he hx hq (by linarith) hg w hw hm⟩

theorem lap_induction {hr : 1 < r} (hr' : 1 < r-2) (z : motionGraph hr)
    (he : ExtendedMotion hr (vectorValue hr z.val.1) U)
    {ha : 1 < a} {hb : 1 < b} {l : b ≤ a} {m : a ≤ r} (hb' : 1 < b-2)
    (har : r = b+2)
    {D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)}
    {E : (motionGraph ha × ℝ) →L[ℝ] (DiskOutput ha × ℝ)}
    (hg : InverseGain ha hb l D) (hg' : InverseGain hr ha m E)
    (hy : LapOutput ha hb l D U) (hy' : LapOutput hr ha m E U) :
    ∀ n : ℕ, MotionOrder (r+2*n) U := by
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨hr,he.2.2.2.1.1,he.2.2.2.2.1⟩
  | succ n ih =>
    have h : r+2*n = b+2*(↑(n+1 : ℕ):ℝ) := by push_cast; linarith
    rw [h] at ih
    have hh := lap_step hr' z he hb' hg hy (n+1) (by omega) ih
    exact lap_step hr' z he (by linarith) hg' hy' (n+1) (by omega) hh

theorem smooth_of_orders (hr : 1 < r) (hh : ∀ n : ℕ, MotionOrder (r+2*n) U) :
    ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ (arcSecond U) := by
  have ht (n : ℕ) : 1 < r+2*n-n := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  constructor
  · apply contDiff_infty.mpr
    intro n
    obtain ⟨_,hp,_⟩ := hh n
    exact plane_pair_finite hp n (ht n)
  · apply contDiff_infty.mpr
    intro n
    obtain ⟨_,_,hp⟩ := hh n
    exact plane_pair_finite hp n (ht n)
end Dust.Spectral
