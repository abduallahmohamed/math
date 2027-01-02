import Ring.EighthBranch
noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 700000

def pathDir (v : XY) (Y : XY → E) (x : XY) := fderiv ℝ Y x v

def wordD : List XY → (XY → E) → XY → E
  | [], Y => Y
  | v :: l, Y => pathDir v (wordD l Y)

lemma pathDir_regular {Y : XY → E} {x : XY} (v : XY) (n : ℕ)
    (h : ContDiffAt ℝ (↑(n+1 : ℕ)) Y x) : ContDiffAt ℝ n (pathDir v Y) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma word_regular {Y : XY → E} {x : XY} (l : List XY) (n : ℕ)
    (h : ContDiffAt ℝ (↑(l.length+n : ℕ)) Y x) : ContDiffAt ℝ n (wordD l Y) x := by
  induction l generalizing n with
  | nil => simpa [wordD] using h
  | cons v l ih =>
    exact pathDir_regular v n (ih (n+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h))

lemma pathDir_lower (L : E →L[ℝ] F) {X : XY → E} {Y : XY → F} {x : XY}
    (v : XY) (hx : DifferentiableAt ℝ X x) (he : L ∘ X =ᶠ[𝓝 x] Y) :
    L (pathDir v X x) = pathDir v Y x := by
  unfold pathDir
  rw [← he.fderiv_eq,(L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
  rfl

lemma word_lower (L : E →L[ℝ] F) {X : XY → E} {Y : XY → F} {x : XY}
    (l : List XY) (hx : ContDiffAt ℝ l.length X x) (he : L ∘ X =ᶠ[𝓝 x] Y) :
    L ∘ wordD l X =ᶠ[𝓝 x] wordD l Y := by
  induction l with
  | nil => exact he
  | cons v l ih =>
    have ht := ih (hx.of_le (by simp))
    have hc := word_regular l 1 hx
    filter_upwards [ht.eventuallyEq_nhds,hc.eventually (by simp)] with y hy hd
    exact pathDir_lower L v (hd.differentiableAt (by simp)) hy
end Dust.Spectral
