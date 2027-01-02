import Ring.DiskC1
noncomputable section
open Filter Set Topology Metric
open scoped ContDiff
namespace Dust.Spectral
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def firstJet (f : E → F) (x : E) := (f x, fderiv ℝ f x)

def pushJet (R : F → G) (v : F × (E →L[ℝ] F)) :=
  (R v.1,(fderiv ℝ R v.1).comp v.2)

lemma firstJet_comp {f : E → F} {R : F → G} {x : E}
    (h : DifferentiableAt ℝ f x) (k : DifferentiableAt ℝ R (f x)) :
    firstJet (R ∘ f) x = pushJet R (firstJet f x) :=
  Prod.ext rfl (fderiv_comp x k h)

lemma jet_near {f : E → F} {R : F → G} {x : E}
    (h : ContDiffAt ℝ 1 f x) (k : ContDiffAt ℝ ∞ R (f x)) :
    ∃ s ∈ 𝓝 x, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ y ∈ s, ∀ g : E → F,
      DifferentiableAt ℝ g y → ‖firstJet g y - firstJet f y‖ < δ →
      ‖firstJet (R ∘ g) y - firstJet (R ∘ f) y‖ ≤ C * ‖firstJet g y - firstJet f y‖ := by
  have hp : ContDiffAt ℝ 1 (pushJet (E := E) R) (firstJet f x) := by
    have h1 : ContDiffAt ℝ 1 R (firstJet f x).1 := k.of_le (by simp)
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ R) (firstJet f x).1 :=
      k.fderiv_right (by simp)
    exact (h1.comp _ contDiffAt_fst).prodMk ((h2.comp _ contDiffAt_fst).clm_comp contDiffAt_snd)
  obtain ⟨K,t,ht,hK⟩ := hp.exists_lipschitzOnWith
  have hk : ∀ᶠ z in 𝓝 (firstJet f x), DifferentiableAt ℝ R (z.1) :=
    (continuous_fst.continuousAt (x := firstJet f x)).tendsto.eventually
      (((k.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono
        (fun _ hz => hz.differentiableAt one_ne_zero))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hk)
  have hc : ContinuousAt (firstJet f) x := h.continuousAt.prodMk_nhds
    (h.continuousAt_fderiv one_ne_zero)
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y ∧ dist (firstJet f y) (firstJet f x) < δ/2 :=
    (h.eventually (by simp)).and (hc (ball_mem_nhds _ (by positivity : 0 < δ/2)))
  refine ⟨_,hs,δ/2,by positivity,K+1,by positivity,?_⟩
  intro y hy g hg he
  obtain ⟨hf,hy⟩ := hy
  rw [← dist_eq_norm] at he
  have ha := hd (show firstJet g y ∈ ball (firstJet f x) δ from
    (dist_triangle _ (firstJet f y) _).trans_lt (by linarith))
  have hb := hd (show firstJet f y ∈ ball (firstJet f x) δ from by
    rw [mem_ball]; linarith)
  rw [firstJet_comp hg ha.2, firstJet_comp (hf.differentiableAt one_ne_zero) hb.2,
    ← dist_eq_norm,← dist_eq_norm]
  exact (hK.dist_le_mul _ ha.1 _ hb.1).trans
    (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
end Dust.Spectral
