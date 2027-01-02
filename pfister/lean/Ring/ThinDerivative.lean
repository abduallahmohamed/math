import Ring.Angular
import Ring.Variation
import Ring.LimitVariation
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite

def resNum (ε a b v u w t : ℝ) :=
  π * (a * (u + 2*v*chord (ε*t)) + b*w)

def resHalf (ε s x z v u w t : ℝ) :=
  x*u+z*w+2*ε*(v*(1+ε*s+ε*x)+(1+ε*s)*(v+u))*scaledChord ε t

theorem variation_rescale {ε : ℝ} (he : 0 < ε) (s a b x z v u w t : ℝ) :
    ε * variation ε (1+ε*s) a b x z v u w (ε*t) =
      resNum ε a b v u w t / (scaledSep ε s x z t * √(scaledSep ε s x z t)) -
      (ε * component ε (1+ε*s) a b x z (ε*t)) *
        (3 * resHalf ε s x z v u w t / scaledSep ε s x z t) := by
  have eq : halfSep ε (1+ε*s) x z v u w (ε*t) = ε^2 * resHalf ε s x z v u w t := by
    unfold halfSep resHalf
    rw [chord_rescale]
    ring
  unfold variation
  rw [mul_sub, ← mul_assoc ε (component ..), eq, sep_rescale,
    Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq he.le, ← mul_div_assoc]
  congr 1
  · rw [← mul_div_mul_left (resNum ε a b v u w t) _ (pow_ne_zero 3 he.ne')]
    congr 1
    · unfold resNum; ring
    · ring
  · rw [← mul_div_mul_left (3 * resHalf ε s x z v u w t) _ (pow_ne_zero 2 he.ne')]
    ring

theorem scaled_variation_limit {s a b x z v u w t : ℝ} (hd : 0 < x^2+z^2) :
    Tendsto (fun ε => ε * variation ε (1+ε*s) a b x z v u w (ε*t)) (𝓝[>] (0:ℝ))
      (𝓝 (π*(a*u+b*w) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)) -
      π*(a*x+b*z) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)) *
        (3*(x*u+z*w)/(x^2+z^2+(π*t)^2)))) := by
  have dp : 0 < x^2+z^2+(π*t)^2 := by positivity
  have ch : Continuous (fun ε => scaledChord ε t) := by
    unfold scaledChord
    exact (continuous_const.mul (continuous_sinc.comp (by fun_prop))).pow 2
  have den : Tendsto (fun ε => scaledSep ε s x z t) (𝓝[>] (0:ℝ))
      (𝓝 (x^2+z^2+(π*t)^2)) := by
    have c : Continuous (fun ε => scaledSep ε s x z t) := by
      unfold scaledSep
      exact continuous_const.add ((show Continuous (fun ε : ℝ => 4*(1+ε*s)*(1+ε*s+ε*x)) by fun_prop).mul ch)
    simpa [scaledSep, scaledChord, show 4 * (π/2*t)^2 = (π*t)^2 by ring] using
      (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hn : Tendsto (fun ε => resNum ε a b v u w t) (𝓝[>] (0:ℝ)) (𝓝 (π*(a*u+b*w))) := by
    have c : Continuous (fun ε => resNum ε a b v u w t) := by unfold resNum chord; fun_prop
    simpa [resNum, chord] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hh : Tendsto (fun ε => resHalf ε s x z v u w t) (𝓝[>] (0:ℝ)) (𝓝 (x*u+z*w)) := by
    have c : Continuous (fun ε => resHalf ε s x z v u w t) := by
      unfold resHalf
      exact continuous_const.add ((show Continuous (fun ε : ℝ => 2*ε*(v*(1+ε*s+ε*x)+(1+ε*s)*(v+u))) by fun_prop).mul ch)
    simpa [resHalf] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have main := rescale_limit (s := s) (a := a) (b := b) (t := t) hd
  apply ((hn.div (den.mul den.sqrt) (mul_pos dp (sqrt_pos.mpr dp)).ne').sub
    (main.mul ((hh.const_mul 3).div den dp.ne'))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact (variation_rescale he s a b x z v u w t).symm

theorem variation_limit {s a b x z v u w : ℝ} (hab : a^2+b^2 ≤ 1) (hd : 0 < x^2+z^2) :
    Tendsto (fun ε => ∫ t in Ioc (0:ℝ) 1, variation ε (1+ε*s) a b x z v u w t)
      (𝓝[>] (0:ℝ)) (𝓝 ((a*u+b*w)/(x^2+z^2) - 2*(a*x+b*z)*(x*u+z*w)/(x^2+z^2)^2)) := by
  let L := max |v| (max (|u| / √(x^2+z^2)) (|w| / √(x^2+z^2)))
  have hv : |v| ≤ L := le_max_left _ _
  have hu : |u| ≤ L * √(x^2+z^2) := (div_le_iff₀ (sqrt_pos.mpr hd)).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have hw : |w| ≤ L * √(x^2+z^2) := (div_le_iff₀ (sqrt_pos.mpr hd)).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  rw [← limit_variation_integral hd]
  refine angular_limit (s := s) (C := 46*L) hd (mul_nonneg (by norm_num)
    ((abs_nonneg v).trans hv)) ?_ ?_ (fun _ => scaled_variation_limit hd)
  · intro ε
    unfold variation component halfSep sep chord
    fun_prop
  · have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (hi.mul_const s)
    have k := h.add (hi.mul_const x)
    filter_upwards [self_mem_nhdsWithin, radii_eventually s x, hi.eventually (ge_mem_nhds zero_lt_one),
      h.eventually (ge_mem_nhds (show 1+0*s < 2 by norm_num)),
      k.eventually (ge_mem_nhds (show 1+0*s+0*x < 2 by norm_num))] with ε he hr he' hs' hr'
    intro t _ hp
    apply (variation_bound he he' hr.1 hs' hr.2 hr' hab hp hv hu hw).trans
    exact le_of_eq (by ring)
end Dust.Finite
#print axioms Dust.Finite.variation_limit
