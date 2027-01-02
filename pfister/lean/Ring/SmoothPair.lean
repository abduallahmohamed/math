import Ring.PairUniform

noncomputable section
namespace Dust.Finite
open MeasureTheory Real Filter Topology Set

private theorem integral_continuousAt {ε S x z : ℝ}
    (he : 0 < ε) (hs : 0 < S) (hr : 0 < S + ε*x) (hd : 0 < x^2+z^2)
    (G : ℝ × ℝ × ℝ → ℝ → ℝ)
    (cont : ∀ p : (ℝ × ℝ × ℝ) × ℝ, 0 < sep ε p.1.1 p.1.2.1 p.1.2.2 p.2 →
      ContinuousAt (Function.uncurry G) p) :
    ContinuousAt (fun y => ∫ t in Ioc (0:ℝ) 1, G y t) (S,x,z) := by
  let U := {y : ℝ × ℝ × ℝ | 0 < y.1} ∩ {y | 0 < y.1 + ε*y.2.1} ∩
    {y | 0 < y.2.1 ^ 2 + y.2.2 ^ 2}
  have hU : IsOpen U := by
    refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).inter
      (isOpen_lt continuous_const ?_)
    all_goals fun_prop
  obtain ⟨K,hK,h0,hsub⟩ := exists_compact_subset (x := (S,x,z)) hU ⟨⟨hs,hr⟩,hd⟩
  have pos (y : ℝ × ℝ × ℝ) (hy : y ∈ K) (t : ℝ) :
      0 < sep ε y.1 y.2.1 y.2.2 t := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := hsub hy
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos he) h3)
      (mul_nonneg (mul_pos (mul_pos (by norm_num) h1) h2).le (sq_nonneg _))
  have ga (p : (ℝ × ℝ × ℝ) × ℝ) (hp : p.1 ∈ K) :
      ContinuousAt (Function.uncurry G) p := cont p (pos p.1 hp p.2)
  have gc : ContinuousOn (Function.uncurry G) (K ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (ga p hp.1).continuousWithinAt
  obtain ⟨C,hc⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn gc
  refine continuousAt_of_dominated (μ := volume.restrict (Ioc (0:ℝ) 1)) (F := G)
    (bound := fun _ => C) ?_ ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · filter_upwards [mem_interior_iff_mem_nhds.mp h0] with y hy
    have hgy : Continuous (G y) := continuous_iff_continuousAt.mpr fun t =>
      (ga (y,t) hy).comp (f := fun s => (y,s)) (by fun_prop)
    exact hgy.aestronglyMeasurable
  · filter_upwards [mem_interior_iff_mem_nhds.mp h0] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hc (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · filter_upwards with t
    exact (ga ((S,x,z),t) (interior_subset h0)).comp (f := fun y => (y,t)) (by fun_prop)

/-- At positive thickness each angular derivative coefficient varies continuously
with the source radius and pair separation, off the axis and the diagonal. -/
theorem diff_continuousAt {ε S a b x z v u w : ℝ}
    (he : 0 < ε) (hs : 0 < S) (hr : 0 < S + ε*x) (hd : 0 < x^2+z^2) :
    ContinuousAt (fun y : ℝ × ℝ × ℝ => diffForce ε y.1 a b y.2.1 y.2.2 v u w) (S,x,z) := by
  apply integral_continuousAt he hs hr hd
    (fun y => variation ε y.1 a b y.2.1 y.2.2 v u w)
  intro p ps
  have pd := (mul_pos ps (sqrt_pos.mpr ps)).ne'
  unfold Function.uncurry variation component halfSep sep chord
  fun_prop (disch := first | exact pd | exact ps.ne')

theorem force_continuousAt {ε S a b x z : ℝ}
    (he : 0 < ε) (hs : 0 < S) (hr : 0 < S + ε*x) (hd : 0 < x^2+z^2) :
    ContinuousAt (fun y : ℝ × ℝ × ℝ => force ε y.1 a b y.2.1 y.2.2) (S,x,z) := by
  apply integral_continuousAt he hs hr hd
    (fun y => component ε y.1 a b y.2.1 y.2.2)
  intro p ps
  have pd := (mul_pos ps (sqrt_pos.mpr ps)).ne'
  unfold Function.uncurry component sep chord
  fun_prop (disch := exact pd)

end Dust.Finite
#print axioms Dust.Finite.diff_continuousAt
#print axioms Dust.Finite.force_continuousAt
