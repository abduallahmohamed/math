import Ring.ResponseContinuity
import Ring.FiniteFrechet

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

variable {ε R m W H a b : ℝ} (x : Base ε R m W)

def movedResponse (a b t : ℝ) (u v : Step R H W) :=
  linearResponse ε a b (shift x.X u.V t) (shiftW x.w u.g t) v.V v.g

theorem response_uniform (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u v : Step R H W, squaredError R
      (movedResponse x a b t u v) (linearResponse ε a b x.X x.w v.V v.g) < η := by
  let C := (W+W)*(92*π*(H+H/m))/m + (W+W)*(2*π)/m
  let K := fun t (i : Step R H W × Step R H W) => movedResponse x a b t i.1 i.2
  let J := fun i : Step R H W × Step R H W => linearResponse ε a b x.X x.w i.2.V i.2.g
  have meas (t : ℝ) (i : Step R H W × Step R H W) :
      StronglyMeasurable (Function.uncurry (K t i)) := by
    have hv : Measurable (shift x.X i.1.V t) := x.hx.add ((measurable_const (a := t)).smul i.1.hv)
    have hg : Measurable (shiftW x.w i.1.g t) := x.hw.add ((measurable_const (a := t)).smul i.1.hg)
    exact linearResponse_meas hv hg i.2.hv i.2.hg
  have bd : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, BoundedDisk R C (K t i) := by
    filter_upwards [small_steps hm hH] with t ht
    intro i
    have hc := (chart_shift he he' hm hH x.radii x.stretch i.1.vb i.1.lip
      (t := t) ⟨ht.1.le, ht.2.2⟩).1
    refine linearResponse_bound he he' hab hm hH (add_nonneg hW hW) hc ?_
      i.2.vb i.2.lip (fun q hq => (i.2.gb q hq).trans (le_add_of_nonneg_right hW))
    intro q hq
    apply (norm_add_le _ _).trans
    refine add_le_add (x.wb q hq) ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.1).trans (i.1.gb q hq)
  have hu := uniform_integral (K := K) (J := J) (C := C) (by unfold C; positivity) meas
    (fun i => linearResponse_meas x.hx x.hw i.2.hv i.2.hg) bd
    (fun f _ hp _ hq hn => response_continuity x (fun t => (f t).1) (fun t => (f t).2)
      he hm hp hq hn) hη
  exact hu.mono fun _ h u v => (h (u,v)).2
end Dust.Finite
#print axioms Dust.Finite.response_uniform
