import Ring.PointSource
import Ring.RegularForce
import Ring.CartesianIntegral
import Ring.PolarAnnulus
import Ring.WeakLimit

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite
variable {L C M k : ℝ} {F G φ u v : Scalar}

lemma pairing_bound (h : Source L C k F G) (g : Probe L M φ u v) (hc : 0 ≤ C)
    {r : ℝ} (hr : r ∈ Ioc 0 L) (t : ℝ) :
    ‖bulk (pairing F G u v) r t‖ ≤ C*M + C*M := by
  have e : bulk (pairing F G u v) r t =
      (r * polarVal F r t) * polarVal u r t + (r * polarVal G r t) * polarVal v r t := by
    unfold bulk pairing polarVal
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul (r * polarVal G r t)]
  exact add_le_add
    (mul_le_mul (h.bounded r hr t).1 (g.bounded r hr t).2.1 (norm_nonneg _) hc)
    (mul_le_mul (h.bounded r hr t).2 (g.bounded r hr t).2.2 (norm_nonneg _) hc)

lemma flux_bound (h : Source L C k F G) (g : Probe L M φ u v) (hc : 0 ≤ C)
    {r : ℝ} (hr : r ∈ Ioc 0 L) (t : ℝ) :
    ‖flux (fun x z => F x z * φ x z) (fun x z => G x z * φ x z) r t‖ ≤ C*M + C*M := by
  have e : flux (fun x z => F x z * φ x z) (fun x z => G x z * φ x z) r t =
      cos t * ((r * polarVal F r t) * polarVal φ r t) +
      sin t * ((r * polarVal G r t) * polarVal φ r t) := by
    unfold flux polarVal
    ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul (sin t)]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one t)).trans ?_)
    ((mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one t)).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul (h.bounded r hr t).1 (g.bounded r hr t).1 (norm_nonneg _) hc
  · rw [norm_mul]
    exact mul_le_mul (h.bounded r hr t).2 (g.bounded r hr t).1 (norm_nonneg _) hc

lemma flux_limit (h : Source L C k F G) (g : Probe L M φ u v) (t : ℝ) :
    Tendsto (fun r => flux (fun x z => F x z * φ x z) (fun x z => G x z * φ x z) r t)
      (𝓝[>] 0) (𝓝 (k * φ 0 0)) := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun r => (r*cos t,r*sin t)) (𝓝[>] (0:ℝ)) (𝓝 (0,0)) := by
    simpa using (hi.mul_const (cos t)).prodMk_nhds (hi.mul_const (sin t))
  apply ((h.limit t).mul (g.center.tendsto.comp ht)).congr'
  filter_upwards with r
  simp only [flux,polarVal,Function.comp_apply,Function.uncurry_apply_pair]
  ring

theorem weak_source (hL : 0 < L) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (h : Source L C k F G) (g : Probe L M φ u v) :
    IntegrableOn (Function.uncurry (pairing F G u v)) (puncture L) ∧
    (∫ p in puncture L, Function.uncurry (pairing F G u v) p) = -(2*π*(k*φ 0 0)) := by
  have hb := fun (r : ℝ) (hr : r ∈ Ioc 0 L) (t : ℝ) => pairing_bound h g hc hr t
  have hn : 0 ≤ C*M+C*M := by positivity
  have hpair := pairing_cont h g
  refine ⟨cartesian_integrable hL hn hpair hb, ?_⟩
  rw [cartesian_integral hL hn hpair hb]
  obtain ⟨Fx,Fz,Gx,Gz,hf,hg,hd⟩ := h.regular
  have hu := hf.mul g.regular
  have hv := hg.mul g.regular
  refine weak_limit hL hn ?_ ?_ (fun r hr t _ => hb r hr t)
    (fun _ hr t _ => flux_bound h g hc hr t) (flux_limit h g) ?_
  · exact continuousOn_fst.mul (polar_cont hpair)
  · exact continuousOn_fst.mul
      ((((Real.continuous_cos.comp continuous_snd).continuousOn).mul (polar_cont hu.cont)).add
        (((Real.continuous_sin.comp continuous_snd).continuousOn).mul (polar_cont hv.cont)))
  intro d hδ hdL
  refine polar_annulus hδ hdL hu hv ?_ ?_
  · intro x z hx
    unfold pairing
    linear_combination φ x z * hd x z hx
  · intro t
    have eq : φ (L*cos t) (L*sin t) = 0 := g.outer t
    simp [flux, polarVal, eq]

end Dust.Finite
#print axioms Dust.Finite.weak_source
