import Ring.PointSource
import Ring.PairDiv
import Ring.RegularForce
import Ring.Residue

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite

private theorem radius_regular (ε S L : ℝ) :
    Regular L (fun x _ => S+ε*x) (fun _ _ => ε) (fun _ _ => 0) := by
  refine ⟨?_, continuousOn_const, continuousOn_const, ?_⟩
  · unfold Function.uncurry
    fun_prop
  intro X Z U W hx hz cu cw r hp
  simpa using ((hx r).const_mul ε).const_add S

/-- The azimuthally averaged force, weighted by the target radius, has
zero divergence away from the source and unit limiting radial flux density. -/
theorem ring_source {ε S L : ℝ} (he : 0<ε) (hs : 1/2 ≤ S)
    (hr : ∀ x z, (x,z) ∈ puncture L → 1/2 ≤ S+ε*x ∧ S+ε*x ≤ 2) :
    Source L (4*π) 1 (fun x z => (S+ε*x)*force ε S 1 0 x z)
      (fun x z => (S+ε*x)*force ε S 0 1 x z) := by
  have hS : 0 < S := by linarith
  have hR (x z : ℝ) (h : (x,z) ∈ puncture L) : 0 < S+ε*x := by linarith [(hr x z h).1]
  constructor
  · have reg (a b : ℝ) := (radius_regular ε S L).mul
      (force_regular (a := a) (b := b) he hS hR)
    refine ⟨_,_,_,_,reg 1 0,reg 0 1,?_⟩
    intro x z h
    linear_combination pair_div he hS (hR x z h) h.1
  · intro r hr' t
    have h := polar_mem hr'.1 hr'.2 t
    have hT := hr _ _ h
    have hrad := hR _ _ h
    have hpos : 0 < r := hr'.1
    have bd (a b : ℝ) (hab : a^2+b^2 ≤ 1) :
        ‖r * polarVal (fun x z => (S+ε*x)*force ε S a b x z) r t‖ ≤ 4*π := by
      have hu := force_bound he hs hT.1 hab h.1
      change ‖force ε S a b (r*cos t) (r*sin t)‖ ≤ 2*π/√((r*cos t)^2+(r*sin t)^2) at hu
      rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one,Real.sqrt_sq hpos.le] at hu
      unfold polarVal
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg hrad.le]
      calc
        _ ≤ r * (2 * (2*π/r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hT.2 hu (norm_nonneg _) (by norm_num)) hpos.le
        _ = _ := by field_simp; ring
    exact ⟨bd 1 0 (by norm_num),bd 0 1 (by norm_num)⟩
  · intro t
    have hd : 0 < cos t ^ 2 + sin t ^ 2 := by rw [cos_sq_add_sin_sq]; norm_num
    have hx := residue (a := 1) (b := 0) he hS (by norm_num) hd
    have hz := residue (a := 0) (b := 1) he hS (by norm_num) hd
    have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hT := ((hi.mul_const (cos t)).const_mul ε).const_add S
    have lim := hT.mul ((hx.const_mul (cos t)).add (hz.const_mul (sin t)))
    have eq : (S + ε * (0 * cos t)) *
        (cos t * ((1*cos t+0*sin t)/(cos t^2+sin t^2)/S) +
         sin t * ((0*cos t+1*sin t)/(cos t^2+sin t^2)/S)) = 1 := by
      rw [cos_sq_add_sin_sq]
      field_simp
      nlinarith [cos_sq_add_sin_sq t]
    rw [eq] at lim
    apply lim.congr'
    filter_upwards with r
    unfold flux polarVal
    ring

end Dust.Finite
#print axioms Dust.Finite.ring_source
