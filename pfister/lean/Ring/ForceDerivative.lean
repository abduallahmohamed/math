import Ring.Variation

/-! Differentiating the angularly integrated force along a moving pair
away from the diagonal. We use a local compact rectangle for the
domination step. The path need only stay off the axis and the diagonal
at the reference time, and the direction need not have unit norm. -/

noncomputable section
namespace Dust.Finite
open MeasureTheory Real Filter Topology Set

theorem force_path_deriv {ε a b y : ℝ} {S X Z V U W : ℝ → ℝ}
    (hs : ∀ r, HasDerivAt S (ε * V r) r)
    (hx : ∀ r, HasDerivAt X (U r) r)
    (hz : ∀ r, HasDerivAt Z (W r) r)
    (cv : Continuous V) (cu : Continuous U) (cw : Continuous W)
    (hS : 0 < S y) (hR : 0 < S y + ε * X y)
    (he : 0 < ε) (hd : 0 < X y ^ 2 + Z y ^ 2) :
    IntegrableOn (variation ε (S y) a b (X y) (Z y) (V y) (U y) (W y)) (Ioc (0:ℝ) 1) ∧
    HasDerivAt (fun r => force ε (S r) a b (X r) (Z r))
      (∫ t in Ioc (0:ℝ) 1, variation ε (S y) a b (X y) (Z y) (V y) (U y) (W y) t) y := by
  have cs : Continuous S := continuous_iff_continuousAt.mpr fun r => (hs r).continuousAt
  have cx : Continuous X := continuous_iff_continuousAt.mpr fun r => (hx r).continuousAt
  have cz : Continuous Z := continuous_iff_continuousAt.mpr fun r => (hz r).continuousAt
  have evt : ∀ᶠ r in 𝓝 y, 0 < S r ∧ 0 < S r + ε * X r ∧ 0 < X r ^ 2 + Z r ^ 2 :=
    (cs.continuousAt.eventually (lt_mem_nhds hS)).and
      (((cs.add (cx.const_mul ε)).continuousAt.eventually (lt_mem_nhds hR)).and
        (((cx.pow 2).add (cz.pow 2)).continuousAt.eventually (lt_mem_nhds hd)))
  obtain ⟨lo, hi, hy, nh, rect⟩ := exists_Icc_mem_subset_of_mem_nhds evt
  have pos (r : ℝ) (hr : r ∈ Icc lo hi) (t : ℝ) : 0 < sep ε (S r) (X r) (Z r) t := by
    obtain ⟨ps, pr, pd⟩ := rect hr
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos he) pd)
      (mul_nonneg (mul_pos (mul_pos (by norm_num) ps) pr).le (sq_nonneg _))
  let F := fun r => component ε (S r) a b (X r) (Z r)
  let G := fun r => variation ε (S r) a b (X r) (Z r) (V r) (U r) (W r)
  have gcont : ContinuousOn (Function.uncurry G) (Icc lo hi ×ˢ Icc (0:ℝ) 1) := by
    intro p hp
    have ps := pos p.1 hp.1 p.2
    have pd := (mul_pos ps (sqrt_pos.mpr ps)).ne'
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) p
    unfold G variation component halfSep sep chord
    fun_prop (disch := first | exact pd | exact ps.ne')
  obtain ⟨C, hc⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn gcont
  have fm (r : ℝ) : Measurable (F r) := by
    unfold F component sep chord
    fun_prop
  have fc : Continuous (F y) := by
    unfold F component sep chord
    fun_prop (disch := intro t; exact (mul_pos (pos y hy t) (sqrt_pos.mpr (pos y hy t))).ne')
  have gm : Measurable (G y) := by
    unfold G variation component halfSep sep chord
    fun_prop
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (F := F) (F' := G) (bound := fun _ => C) nh
    (Eventually.of_forall fun r => (fm r).aestronglyMeasurable)
    (fc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) gm.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      intro r hr
      exact hc (r,t) ⟨hr, Ioc_subset_Icc_self ht⟩)
    (integrableOn_const measure_Ioc_lt_top.ne)
    (ae_of_all _ fun t r hr => component_deriv (hs r) (hx r) (hz r) (pos r hr t))

theorem force_deriv {ε S a b x z v u w : ℝ}
    (hS : 0 < S) (hR : 0 < S + ε*x) (he : 0 < ε) (hd : 0 < x^2 + z^2) :
    HasDerivAt (fun y => force ε (S+y*(ε*v)) a b (x+y*u) (z+y*w))
      (∫ t in Ioc (0:ℝ) 1, variation ε S a b x z v u w t) 0 := by
  have d := force_path_deriv (ε := ε) (a := a) (b := b) (y := 0)
    (S := fun y => S+y*(ε*v)) (X := fun y => x+y*u) (Z := fun y => z+y*w)
    (V := fun _ => v) (U := fun _ => u) (W := fun _ => w)
    (fun y => by simpa using ((hasDerivAt_id' y).mul_const (ε*v)).const_add S)
    (fun y => by simpa using ((hasDerivAt_id' y).mul_const u).const_add x)
    (fun y => by simpa using ((hasDerivAt_id' y).mul_const w).const_add z)
    continuous_const continuous_const continuous_const
    (by simpa using hS) (by simpa using hR) he (by simpa using hd)
  simpa using d.2
end Dust.Finite
#print axioms Dust.Finite.force_path_deriv
#print axioms Dust.Finite.force_deriv

