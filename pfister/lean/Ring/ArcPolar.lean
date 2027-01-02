import Ring.ArcRadial

noncomputable section
open Dust.Finite Dust.Clock Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral

private lemma arc_arg_repr (x : XY) :
    (rad x * cos (asC x).arg,rad x * sin (asC x).arg) = x := by
  rw [← asC_norm]
  exact Prod.ext (Complex.norm_mul_cos_arg (asC x)) (Complex.norm_mul_sin_arg (asC x))

private lemma arc_turn_inv (θ : ℝ) (x : XY) :
    turnXY θ (turnXY (-θ) x) = x := by
  calc
    _ = turnXY θ (turnXY (-θ)
        (rad x * cos (asC x).arg,rad x * sin (asC x).arg)) := by rw [arc_arg_repr]
    _ = x := by rw [turn_polar,turn_polar,add_neg_cancel_left,arc_arg_repr]

private lemma arc_arg_right (z : XY) (h : 0 < z.1) :
    arctan (z.2 / z.1) = (asC z).arg := by
  have hm := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff (z := asC z) |>.mpr (Or.inl h))
  change arctan ((asC z).im / (asC z).re) = _
  rw [← Complex.tan_arg,arctan_tan hm.1 hm.2]

/-- Center the angle chart at the chosen point, including on the negative real axis. -/
theorem arc_polar (x : XY) (hx : 0 < rad x) :
    ∃ θ : ℝ, θ ∈ Icc (-π) π ∧ ∃ a : XY → ℝ, a x = θ ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y ∧ ContDiffAt ℝ ∞ rad y ∧
        turnXY (a y) (rad y,0) = y) := by
  let θ := (asC x).arg
  let z := turnXY (-θ)
  have hz : ContDiff ℝ ∞ z := by unfold z turnXY; fun_prop
  have hzx : z x = (rad x,0) := by
    calc
      z x = turnXY (-θ) (rad x * cos θ,rad x * sin θ) :=
        congrArg z (arc_arg_repr x).symm
      _ = _ := by rw [turn_polar]; simp
  have hx' : 0 < (z x).1 := by rw [hzx]; exact hx
  refine ⟨θ,⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩,
    fun y => θ + arctan ((z y).2 / (z y).1),by simp [hzx],?_⟩
  filter_upwards [hz.continuous.fst.continuousAt.eventually (lt_mem_nhds hx'),
    rad_cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy hr
  refine ⟨contDiffAt_const.add
    ((hz.snd.contDiffAt.div hz.fst.contDiffAt hy.ne').arctan),?_,?_⟩
  · have hn : y.1^2+y.2^2 ≠ 0 := by
      intro h
      simp [rad,h] at hr
    unfold rad
    fun_prop (disch := exact hn)
  · rw [arc_arg_right _ hy]
    simp only [turnXY,zero_mul,sub_zero,add_zero]
    rw [← turn_polar,← show rad (z y) = rad y from rad_turnXY _ _,arc_arg_repr]
    exact arc_turn_inv θ y

end Dust.Spectral
