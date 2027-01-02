import Ring.ChartStar
import Ring.AccelerationSpin

noncomputable section
open Real Filter Topology
namespace Dust.Spectral
set_option maxHeartbeats 1500000

variable {f : Dust.Fields} {x : Space}

private lemma pair_switch (hc : CurrentRegular f) (v w : Vec) :
    pairing (f.g x) v w = pairing (f.g x) w v := by
  unfold pairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hc.symm x j i]
  ring

private lemma pair_constant (hc : CurrentRegular f)
    {c : ℝ → Space} {d : Space} {u w : ℝ → Vec} {v z : Vec} {K : ℝ}
    (hp : c 0 = x) (hd : HasDerivAt c d 0)
    (hu : HasDerivAt u v 0) (hw : HasDerivAt w z 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), pairing (f.g (c t)) (u t) (w t) = K) :
    fderiv ℝ (fun y => pairing (f.g y) (u 0) (w 0)) x d +
      pairing (f.g x) v (w 0) + pairing (f.g x) (u 0) z = 0 := by
  subst x
  let D : Tensor := fun i j => fderiv ℝ (fun y => f.g y i j) (c 0) d
  have hg (i j : Index) : HasDerivAt (fun t => f.g (c t) i j) (D i j) 0 :=
    ((hc.metric i j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hf : DifferentiableAt ℝ (fun y => pairing (f.g y) (u 0) (w 0)) (c 0) := by
    unfold pairing
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro j _
    exact (((hc.metric i j).differentiable (by simp) _).mul_const _).mul_const _
  have hg' : HasDerivAt (fun t => pairing (f.g (c t)) (u 0) (w 0))
      (pairing D (u 0) (w 0)) 0 := by
    unfold pairing
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hg i j).mul_const _).mul_const _
  rw [(hf.hasFDerivAt.comp_hasDerivAt 0 hd).unique hg']
  have hm : HasDerivAt (fun t => pairing (f.g (c t)) (u t) (w t))
      (pairing D (u 0) (w 0) + pairing (f.g (c 0)) v (w 0) +
        pairing (f.g (c 0)) (u 0) z) 0 := by
    unfold pairing
    simp only [← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (((hg i j).fun_mul (hasDerivAt_pi.mp hu i)).fun_mul
      (hasDerivAt_pi.mp hw j)).congr_deriv (by ring)
  exact hm.unique ((hasDerivAt_const (0:ℝ) K).congr_of_eventuallyEq he)

private lemma spin_tangent (x : Space) :
    HasDerivAt (fun t => spin t x) (spacePart (axial x)) 0 := by
  have h₀ := ((hasDerivAt_cos 0).mul_const (x 0)).fun_sub ((hasDerivAt_sin 0).mul_const (x 1))
  have h₁ := ((hasDerivAt_sin 0).mul_const (x 0)).fun_add ((hasDerivAt_cos 0).mul_const (x 1))
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [spacePart,axial,spin,rotation,xy] using h₀
  · simpa [spacePart,axial,spin,rotation,xy] using h₁
  · exact hasDerivAt_const _ (x 2)

private lemma lift_tangent (v : Vec) :
    HasDerivAt (fun t => liftSpin t v) (axial (spacePart v)) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hasDerivAt_const _ (v 0)
  | succ j => exact hasDerivAt_pi.mp (spin_tangent (spacePart v)) j

private lemma kill_pair (hc : CurrentRegular f) (hs : AxialFields f) (x : Space) (v : Vec) :
    fderiv ℝ (fun y => pairing (f.g y) v v) x (spacePart (axial x)) +
      2 * pairing (f.g x) (axial (spacePart v)) v = 0 := by
  have hx : spin 0 x = x := by ext i; fin_cases i <;> simp [spin,rotation,xy]
  have hv : liftSpin 0 v = v := by ext i; fin_cases i <;> simp [liftSpin,spacePart,spin,rotation,xy]
  have h := pair_constant hc hx (spin_tangent x) (lift_tangent v) (lift_tangent v)
    (Eventually.of_forall (fun t => hs.metric t x v v))
  rw [hv,pair_switch hc v (axial (spacePart v))] at h
  linarith

theorem accel_orthogonal (hc : CurrentRegular f) (hs : AxialFields f) {L : ℝ}
    (hu : ∀ᶠ y in 𝓝 x, pairing (f.g y) (f.u y) (f.u y) = -1)
    (hl : ∀ᶠ y in 𝓝 x, pairing (f.g y) (f.u y) (axial y) = L) :
    let A : Vec := fun i => f.acceleration i x
    pairing (f.g x) A (f.u x) = 0 ∧ pairing (f.g x) A (axial x) = 0 := by
  intro A
  let d := spacePart (f.u x)
  let dv := fderiv ℝ f.u x d
  let c : ℝ → Space := fun t => x + t • d
  have hx : c 0 = x := by simp [c]
  have hd : HasDerivAt c d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)
  have ht : Tendsto c (𝓝 0) (𝓝 x) := hx ▸ hd.continuousAt
  have hf : DifferentiableAt ℝ f.u x := differentiableAt_pi.mpr
    (fun i => (hc.velocity i).differentiable (by simp) _)
  have hf' : HasDerivAt (fun t => f.u (c t)) dv 0 := by
    have hh : HasFDerivAt f.u (fderiv ℝ f.u x) (c 0) := by rw [hx]; exact hf.hasFDerivAt
    exact hh.comp_hasDerivAt 0 hd
  have ha : HasDerivAt (fun t => axial (c t)) (axial d) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const _ (0:ℝ)
    · exact (hasDerivAt_pi.mp hd 1).neg
    · exact hasDerivAt_pi.mp hd 0
    · exact hasDerivAt_const _ (0:ℝ)
  have hu' := pair_constant hc hx hd hf' hf' (ht.eventually hu)
  have hl' := pair_constant hc hx hd ha hf' (K:=L) (by
    filter_upwards [ht.eventually hl] with t ht'
    rw [pair_switch hc]
    exact ht')
  rw [hx,pair_switch hc dv] at hu'
  rw [hx] at hl'
  have hk := kill_pair hc hs x (f.u x)
  unfold dv d at hu' hl'
  unfold A
  constructor
  · rw [pair_switch hc,accel_pair hc]
    linarith only [hu']
  · rw [pair_switch hc,accel_pair hc]
    linarith only [hl',hk]

end Dust.Spectral
