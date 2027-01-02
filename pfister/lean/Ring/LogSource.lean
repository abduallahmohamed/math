import Ring.PointSource
import Ring.CurlSource

noncomputable section
open Real Set Filter Topology
namespace Dust.Finite

private def logXX (x z : ℝ) := (z^2-x^2)/(x^2+z^2)^2
private def logXZ (x z : ℝ) := -(2*x*z)/(x^2+z^2)^2

private theorem log_regular_x (L : ℝ) :
    Regular L (fun x z => x/(x^2+z^2)) logXX logXZ := by
  constructor
  · exact continuousOn_fst.div ((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2))
      (fun _ h => h.1.ne')
  · exact ((continuousOn_snd.pow 2).sub (continuousOn_fst.pow 2)).div
      (((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2)).pow 2)
      (fun _ h => pow_ne_zero 2 h.1.ne')
  · exact ((continuousOn_const.mul continuousOn_fst).mul continuousOn_snd).neg.div
      (((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2)).pow 2)
      (fun _ h => pow_ne_zero 2 h.1.ne')
  · intro X Z U W hx hz _ _ r h
    have hd : X r ^ 2 + Z r ^ 2 ≠ 0 := h.1.ne'
    convert (hx r).div (((hx r).pow 2).add ((hz r).pow 2)) hd using 1
    simp only [logXX, logXZ, Pi.add_apply, Pi.pow_apply]
    ring

private theorem log_regular_z (L : ℝ) :
    Regular L (fun x z => z/(x^2+z^2)) logXZ (fun x z => -logXX x z) := by
  constructor
  · exact continuousOn_snd.div ((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2))
      (fun _ h => h.1.ne')
  · exact (log_regular_x L).dz
  · exact (log_regular_x L).dx.neg
  · intro X Z U W hx hz _ _ r h
    have hd : X r ^ 2 + Z r ^ 2 ≠ 0 := h.1.ne'
    convert (hz r).div (((hx r).pow 2).add ((hz r).pow 2)) hd using 1
    simp only [logXX, logXZ, Pi.add_apply, Pi.pow_apply]
    ring

private theorem log_polar {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r * polarVal (fun x z => x/(x^2+z^2)) r t = cos t ∧
    r * polarVal (fun x z => z/(x^2+z^2)) r t = sin t := by
  have hd : (r*cos t)^2 + (r*sin t)^2 = r^2 := by
    rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
  simp only [polarVal, hd]
  constructor <;> field_simp

theorem log_source (L : ℝ) :
    Source L 1 1 (fun x z => x/(x^2+z^2)) (fun x z => z/(x^2+z^2)) := by
  constructor
  · exact ⟨_,_,_,_,log_regular_x L,log_regular_z L,fun x z _ => add_neg_cancel _⟩
  · intro r h t
    rw [(log_polar h.1 t).1,(log_polar h.1 t).2]
    exact ⟨abs_cos_le_one t,abs_sin_le_one t⟩
  · intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have e := log_polar (show 0 < r from hr) t
    rw [flux,mul_add,mul_left_comm r (cos t),mul_left_comm r (sin t),e.1,e.2]
    simpa only [sq] using (cos_sq_add_sin_sq t).symm

theorem log_curl (L : ℝ) :
    Source L 1 0 (fun x z => z/(x^2+z^2)) (fun x z => -(x/(x^2+z^2))) := by
  constructor
  · exact ⟨_,_,_,_,log_regular_z L,(log_regular_x L).neg,fun x z _ => add_neg_cancel _⟩
  · intro r h t
    obtain ⟨h₁,h₂⟩ := (log_source L).bounded r h t
    exact ⟨h₂,by simpa [polarVal] using h₁⟩
  · intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have e := log_polar (show 0 < r from hr) t
    rw [flux,mul_add,mul_left_comm r (cos t),mul_left_comm r (sin t),e.2]
    simp only [polarVal] at e ⊢
    rw [mul_neg,e.1]
    ring
end Dust.Finite
#print axioms Dust.Finite.log_source
#print axioms Dust.Finite.log_curl
