import Ring.SignedSource

noncomputable section
open MeasureTheory Set
namespace Dust.Finite

def localized (u : XY → XY) (F : XY → ℝ) (p : XY) := diskCutoff p * F (deform u p)

variable {u : XY → XY} {s : Set XY} {k : NNReal} {F : XY → ℝ}

theorem LocalChart.integrable_comp (h : LocalChart u k s) (hf : IntegrableOn F (closedRegion 4)) :
    IntegrableOn (F ∘ deform u) (closedRegion 3) := by
  have ha : ∀ p ∈ closedRegion 3, HasFDerivWithinAt (deform u)
      (fderiv ℝ (deform u) p) (closedRegion 3) p :=
    fun p _ => (h.forward.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt
  have hi : IntegrableOn F (deform u '' closedRegion 3) := by
    apply hf.mono_set
    rintro _ ⟨p,hp,rfl⟩
    exact (h.image_small hp).le
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_closedRegion 3) ha h.left.injective.injOn] at hi
  have hc : Continuous (fun p => (fderiv ℝ (deform u) p).det) :=
    ContinuousLinearMap.continuous_det.comp (h.forward.continuous_fderiv (by simp))
  have hv := hi.continuousOn_mul (hc.inv₀ (fun p => (h.positive p).ne')).continuousOn
    (compact_closedRegion 3)
  apply hv.congr
  filter_upwards with p
  simp only [smul_eq_mul,abs_of_pos (h.positive p),Function.comp_apply,
    Pi.inv_apply,inv_mul_cancel_left₀ (h.positive p).ne']

theorem LocalChart.localized_integrable (h : LocalChart u k s)
    (hf : IntegrableOn F (closedRegion 4)) (g : XY → ℝ) (hg : Continuous g) :
    Integrable (fun p => localized u F p * g p) := by
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    (((h.integrable_comp hf).continuousOn_mul diskCutoff_smooth.continuous.continuousOn
      (compact_closedRegion 3)).mul_continuousOn hg.continuousOn (compact_closedRegion 3))
  intro p hp
  by_contra hn
  have hh : (3:ℝ)^2 < p.1^2+p.2^2 := lt_of_not_ge hn
  exact hp (by simp [localized,diskCutoff_zero (p := p) (by linarith)])

end Dust.Finite
