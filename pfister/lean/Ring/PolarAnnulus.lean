import Ring.Current
import Ring.Annulus

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite

variable {L d : ℝ} {F Fx Fz G Gx Gz D : Scalar}

private lemma radial_deriv (hf : Regular L F Fx Fz) {r : ℝ} (hr : 0 < r) (hl : r ≤ L) (t : ℝ) :
    HasDerivAt (fun s => polarVal F s t)
      (polarVal Fx r t * cos t + polarVal Fz r t * sin t) r := by
  exact hf.path (fun s => s*cos t) (fun s => s*sin t) (fun _ => cos t) (fun _ => sin t)
    (fun s => by simpa using (hasDerivAt_id' s).mul_const (cos t))
    (fun s => by simpa using (hasDerivAt_id' s).mul_const (sin t))
    continuous_const continuous_const r (polar_mem hr hl t)

private lemma angular_deriv (hf : Regular L F Fx Fz) {r : ℝ} (hr : 0 < r) (hl : r ≤ L) (t : ℝ) :
    HasDerivAt (polarVal F r)
      (polarVal Fx r t * (r * -sin t) + polarVal Fz r t * (r * cos t)) t := by
  exact hf.path (fun s => r*cos s) (fun s => r*sin s) (fun s => r * -sin s) (fun s => r * cos s)
    (fun s => (Real.hasDerivAt_cos s).const_mul r)
    (fun s => (Real.hasDerivAt_sin s).const_mul r)
    (by fun_prop) (by fun_prop) t (polar_mem hr hl t)

/-- Polar divergence on an annulus, including the inner boundary term. -/
theorem polar_annulus (hd : 0 < d) (hl : d < L) (hf : Regular L F Fx Fz)
    (hg : Regular L G Gx Gz) (hdiv : ∀ x z, (x,z) ∈ puncture L → Fx x z + Gz x z = D x z)
    (hz : ∀ t : ℝ, flux F G L t = 0) :
    (∫ r in Ioc d L, ∫ t in Ioc 0 (2*π), bulk D r t) = -(∫ t in Ioc 0 (2*π), flux F G d t) := by
  let B : Scalar := fun r t => cos t * polarVal G r t - sin t * polarVal F r t
  let U : Scalar := fun r t =>
    1 * (cos t * polarVal F r t + sin t * polarVal G r t) +
    r * (cos t * (polarVal Fx r t * cos t + polarVal Fz r t * sin t) +
      sin t * (polarVal Gx r t * cos t + polarVal Gz r t * sin t))
  let V : Scalar := fun r t =>
    (-sin t * polarVal G r t + cos t * (polarVal Gx r t * (r * -sin t) +
      polarVal Gz r t * (r * cos t))) -
    (cos t * polarVal F r t + sin t * (polarVal Fx r t * (r * -sin t) +
      polarVal Fz r t * (r * cos t)))
  have hu (r : ℝ) (hr : r ∈ Icc d L) (t : ℝ) (_ht : t ∈ Icc 0 (2*π)) :
      HasDerivAt (fun s => flux F G s t) (U r t) r := by
    exact (hasDerivAt_id' r).mul
      (((radial_deriv hf (hd.trans_le hr.1) hr.2 t).const_mul (cos t)).add
      ((radial_deriv hg (hd.trans_le hr.1) hr.2 t).const_mul (sin t)))
  have hv (r : ℝ) (hr : r ∈ Icc d L) (t : ℝ) (_ht : t ∈ Icc 0 (2*π)) :
      HasDerivAt (B r) (V r t) t := by
    exact ((Real.hasDerivAt_cos t).mul (angular_deriv hg (hd.trans_le hr.1) hr.2 t)).sub
      ((Real.hasDerivAt_sin t).mul (angular_deriv hf (hd.trans_le hr.1) hr.2 t))
  have cp {J : Scalar} (hj : ContinuousOn (Function.uncurry J) (puncture L)) :
      ContinuousOn (fun p : ℝ × ℝ => polarVal J p.1 p.2) (Icc d L ×ˢ Icc 0 (2*π)) := by
    exact hj.comp (f := fun p : ℝ × ℝ => (p.1*cos p.2,p.1*sin p.2)) (by fun_prop)
      (fun p h => polar_mem (hd.trans_le h.1.1) h.1.2 p.2)
  have cf := cp hf.cont
  have cfx := cp hf.dx
  have cfz := cp hf.dz
  have cg := cp hg.cont
  have cgx := cp hg.dx
  have cgz := cp hg.dz
  have cu : ContinuousOn (Function.uncurry U) (Icc d L ×ˢ Icc 0 (2*π)) := by
    simp only [U]
    fun_prop
  have cv : ContinuousOn (Function.uncurry V) (Icc d L ×ˢ Icc 0 (2*π)) := by
    simp only [V]
    fun_prop
  have hp (r : ℝ) (_hr : r ∈ Icc d L) : B r (2*π) = B r 0 := by simp [B, polarVal]
  refine Eq.trans ?_ (annulus hd hl hu hv cu cv hp (fun t _ => hz t))
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r hr
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro t _
  have eq : polarVal D r t = polarVal Fx r t + polarVal Gz r t :=
    (hdiv _ _ (polar_mem (hd.trans hr.1) hr.2 t)).symm
  dsimp only [bulk, U, V]
  rw [eq]
  linear_combination -r * (polarVal Fx r t + polarVal Gz r t) * cos_sq_add_sin_sq t
end Dust.Finite
#print axioms Dust.Finite.polar_annulus
