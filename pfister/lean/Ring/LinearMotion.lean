import Ring.GravityTurn
import Ring.SplitWaves

noncomputable section
open Dust.Finite Dust.Clock Set
open scoped ComplexConjugate
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ} {h : 1 < a} {r : ℝ}
set_option maxHeartbeats 700000

def lapValue (h : 1 < a) (V : DiskVector h) (r θ : ℝ) :=
  encode (vectorValue h V (turnXY θ (r,0)))

lemma lap_add (X Y : DiskVector h) (r : ℝ) :
    lapValue h (X+Y) r = fun θ => lapValue h X r θ + lapValue h Y r θ := by
  funext θ
  simp [lapValue,encode,vectorValue,diskValue]
  ring

lemma PureMode.lap {X : DiskVector h} {k : ℤ} (hx : PureMode h X k)
    (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
    lapValue h X r θ = (amplitude h X r:ℂ) * circleMap 0 1 θ ^ (-k) := by
  have he (x : XY) : encode x = conj (asC x) := by
    apply Complex.ext <;> simp [encode,asC]
  have hw := hx r hr θ
  simp only [Function.comp_apply] at hw
  rw [lapValue,he,show turnXY θ (r,0) = (r*Real.cos θ,r*Real.sin θ) by simp [turnXY],
    hw,map_mul,Complex.conj_ofReal,map_zpow₀,← Complex.inv_eq_conj (by simp),inv_zpow,zpow_neg]

lemma PureMode.accel {X : DiskVector h} {k : ℤ} (hx : PureMode h X k)
    (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
    HasDerivAt (deriv (lapValue h X r))
      (-((k:ℂ)^2)*(amplitude h X r:ℂ) * circleMap 0 1 θ ^ (-k)) θ := by
  have he : deriv (lapValue h X r) = fun t =>
      (amplitude h X r:ℂ)*(Complex.I*(-k:ℤ))*circleMap 0 1 t ^ (-k) := by
    rw [funext (hx.lap hr)]
    funext t
    rw [((wave_deriv (-k) t).const_mul (amplitude h X r:ℂ)).deriv]
    ring
  rw [he]
  convert (wave_deriv (-k) θ).const_mul ((amplitude h X r:ℂ)*(Complex.I*(-k:ℤ))) using 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

lemma PureMode.diff {X : DiskVector h} {k : ℤ} (hx : PureMode h X k)
    (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) : DifferentiableAt ℝ (lapValue h X r) θ := by
  rw [funext (hx.lap hr)]
  exact ((wave_deriv (-k) θ).const_mul _).differentiableAt

/-- Homogeneous physical linearized equation on each circular lap, encoded
as horizontal component minus i times vertical component. -/
def LinearMotion (ha : 1 < a-1) (hn : a ≤ 2*n) (V : DiskVector (show 1 < a by linarith)) :=
  let h : 1 < a := by linarith
  ∀ r ∈ Ioc (0:ℝ) 2, ∀ θ : ℝ,
    (p normalizedWeight r:ℂ) * deriv (deriv (lapValue h V r)) θ +
      sampleMap h (turnXY θ (r,0)) (gravityLinear ha hn V) = 0

lemma separate_pair (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X Y : DiskVector (show 1 < a by linarith)) {m : ℕ} (hm : 1 ≤ m) :
    let h : 1 < a := by linarith
    PureMode h X (1-(m:ℤ)) → PureMode h Y (1+(m:ℤ)) →
    LinearMotion ha hn (X+Y) →
    ∀ r ∈ Ioc (0:ℝ) 2,
      sampleMap h (r,0) (gravityLinear ha hn X) =
        ((p normalizedWeight r*((1+(m:ℝ))^2*amplitude h Y r):ℝ):ℂ) ∧
      sampleMap h (r,0) (gravityLinear ha hn Y) =
        ((p normalizedWeight r*((1-(m:ℝ))^2*amplitude h X r):ℝ):ℂ) := by
  intro h hx hy he r hr
  rw [← sub_eq_zero,← sub_eq_zero (a := sampleMap h (r,0) (gravityLinear ha hn Y))]
  apply split_waves (j := -(1+(m:ℤ))) (k := -(1-(m:ℤ))) (by omega)
  intro θ
  have hd : deriv (lapValue h (X+Y) r) =
      deriv (lapValue h X r) + deriv (lapValue h Y r) := by
    rw [lap_add]
    funext t
    exact deriv_add (hx.diff hr t) (hy.diff hr t)
  have hh := he r hr θ
  rw [hd,((hx.accel hr θ).add (hy.accel hr θ)).deriv,gravity_add,map_add,
    gravity_turn ha hn X hr θ hx,gravity_turn ha hn Y hr θ hy,
    show 1-(m:ℤ)-2 = -(1+(m:ℤ)) by ring,show 1+(m:ℤ)-2 = -(1-(m:ℤ)) by ring] at hh
  push_cast at hh ⊢
  linear_combination hh

theorem linear_pair_kernel (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X Y : DiskVector (show 1 < a by linarith)) {m : ℕ} (hm : 1 ≤ m) :
    let h : 1 < a := by linarith
    PureMode h X (1-(m:ℤ)) → PureMode h Y (1+(m:ℤ)) → LinearMotion ha hn (X+Y) →
    Y = 0 ∧ (m ≠ 1 → X = 0) ∧
      ∀ x ∈ closedRegion 2, vectorValue h X x = (amplitude h X 2,0) := by
  intro h hx hy he
  have hp := separate_pair ha hn X Y hm hx hy he
  exact disk_pair_rigidity ha hn X Y hm hx hy (fun r hr => (hp r hr).1)
    (fun r hr => (hp r hr).2)

theorem linear_radial_kernel (ha : 1 < a-1) (hn : a ≤ 2*n)
    (X : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    PureMode h X 1 → LinearMotion ha hn X → X = 0 := by
  intro h hx he
  apply disk_radial_kernel ha hn X hx
  intro r hr
  have hh := he r hr 0
  rw [(hx.accel hr 0).deriv] at hh
  simp [circleMap,turnXY] at hh
  push_cast
  linear_combination hh

end Dust.Spectral
