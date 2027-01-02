import Ring.PairTaylor
import Ring.ResponseBound

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

structure Base (ε R m W : ℝ) where
  X : Plane → Plane
  w : Plane → ℝ
  hx : Measurable X
  hw : Measurable w
  wb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W
  radii : ∀ p ∈ ball 0 R, 3/4 ≤ 1+ε*X p 0 ∧ 1+ε*X p 0 ≤ 3/2
  stretch : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, 2*m*‖p-q‖ ≤ ‖X p-X q‖

structure Step (R H W : ℝ) where
  V : Plane → Plane
  g : Plane → ℝ
  hv : Measurable V
  hg : Measurable g
  vb : ∀ q ∈ ball 0 R, |V q 0| ≤ H
  lip : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, ‖V p-V q‖ ≤ H*‖p-q‖
  gb : ∀ q ∈ ball 0 R, ‖g q‖ ≤ W

variable {ε R m W H a b : ℝ}

lemma Base.chart (x : Base ε R m W) (hm : 0 < m) : Chart ε R m x.X := by
  constructor
  · intro p hp
    constructor <;> linarith [x.radii p hp]
  · intro p hp q hq
    exact le_trans (by gcongr; linarith) (x.stretch p hp q hq)

lemma small_steps (hm : 0 < m) (hH : 0 < H) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t ≤ 1 ∧ t ≤ min (1/(4*H)) (m/H) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h : 0 < min (1/(4*H)) (m/H) := by positivity
  filter_upwards [self_mem_nhdsWithin, hi.eventually (ge_mem_nhds zero_lt_one),
    hi.eventually (ge_mem_nhds h)] with t ht ht' ht'' using ⟨ht,ht',ht''⟩

def quotient (x : Base ε R m W) (a b t : ℝ) (d : Step R H W) : DiskKernel :=
  fun p q => (kernel ε a b (shift x.X d.V t) (shiftW x.w d.g t) p q -
    kernel ε a b x.X x.w p q)/t

theorem finite_taylor (x : Base ε R m W) (he : 0 < ε) (he' : ε ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d : Step R H W,
      squaredError R (quotient x a b t d) (linearResponse ε a b x.X x.w d.V d.g) < η := by
  let C := W*(92*π*(H+H/m))/m + W*(2*π)/m
  suffices h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d : Step R H W,
      let K := quotient x a b t d
      let J := linearResponse ε a b x.X x.w d.V d.g
      IntegrableOn (fun p => ‖fieldError R K J p‖^2) (ball 0 R) ∧ squaredError R K J < η from
    h.mono fun _ ht d => (ht d).2
  refine uniform_integral (K := quotient x a b)
    (J := fun d => linearResponse ε a b x.X x.w d.V d.g)
    (C := C) (by unfold C; positivity) ?_
    (fun d => linearResponse_meas x.hx x.hw d.hv d.hg) ?_ ?_ hη
  · intro t d
    have hv : Measurable (shift x.X d.V t) := x.hx.add ((measurable_const (a := t)).smul d.hv)
    have hg : Measurable (shiftW x.w d.g t) := x.hw.add ((measurable_const (a := t)).smul d.hg)
    have mk {Y : Plane → Plane} {f : Plane → ℝ} (hy : Measurable Y) (hf : Measurable f) :=
      measurable_kernel (ε := ε) (a := a) (b := b) hy hf
    exact (((mk hv hg).measurable.sub (mk x.hx x.hw).measurable).div_const t).stronglyMeasurable
  · filter_upwards [small_steps hm hH] with t ht
    intro d p hp q hq hn
    have h (r : ℝ) (hr : r ∈ Icc 0 t) := chart_shift he he' hm hH x.radii x.stretch
      d.vb d.lip (t := r) ⟨hr.1, hr.2.trans ht.2.2⟩
    exact quotient_bound he he' hab hm (L := H+H/m) (by positivity) hW ht.1 hn
      (x.wb q hq) (d.gb q hq) ((d.vb q hq).trans (le_add_of_nonneg_right (by positivity)))
      (fun r hr => (h r hr).1.radii p hp) (fun r hr => (h r hr).1.radii q hq)
      (fun r hr => (h r hr).1.stretch p hp q hq) (fun r hr => (h r hr).2 p hp q hq)
  intro f p hp q hq hn
  refine pair_taylor (V := fun t => (f t).V) (g := fun t => (f t).g) he hm hp hq hn
    (x.chart hm) ?_ (fun t => (f t).vb q hq) (fun t => (f t).lip p hp q hq)
    (fun t => (f t).gb q hq)
  filter_upwards [small_steps hm hH] with t ht
  exact fun r hr => (chart_shift he he' hm hH x.radii x.stretch (f t).vb (f t).lip
    (t := r) ⟨hr.1, hr.2.trans ht.2.2⟩).1

end Dust.Finite
#print axioms Dust.Finite.finite_taylor
