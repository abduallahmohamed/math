import Ring.JetLimit
noncomputable section
open Filter Set Topology
namespace Dust.Spectral
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
def JetBound (δ : ℝ) (x : E) (f g : E → F) :=
  DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧ ‖f x - g x‖ ≤ δ ∧
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ δ

lemma JetBound.pair {δ : ℝ} {x : E} {f g : E → F} {u v : E → G}
    (h : JetBound δ x f g) (k : JetBound δ x u v) :
    JetBound δ x (fun p => (f p,u p)) (fun p => (g p,v p)) := by
  refine ⟨h.1.prodMk k.1,h.2.1.prodMk k.2.1,?_,?_⟩
  · rw [Prod.norm_def]
    exact max_le h.2.2.1 k.2.2.1
  rw [(h.1.hasFDerivAt.prodMk k.1.hasFDerivAt).fderiv,
    (h.2.1.hasFDerivAt.prodMk k.2.1.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h.2.2.2)
  intro p
  rw [Prod.norm_def]
  exact max_le (((fderiv ℝ f x - fderiv ℝ g x).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right h.2.2.2 (norm_nonneg _)))
    (((fderiv ℝ u x - fderiv ℝ v x).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right k.2.2.2 (norm_nonneg _)))

abbrev ThinIndex := ↥(Ioc (0:ℝ) (1/24))
def JetClose (A : ℝ) (f : ThinIndex → ForceParam → F) (g : ForceParam → F) :=
  ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[>] (0:ℝ),
    ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ x : ForceParam, ‖x.1‖ < η → ‖x.2‖ < A →
      JetBound δ x (f ⟨e,he⟩) g

lemma JetClose.pair {A : ℝ} {f : ThinIndex → ForceParam → F} {g : ForceParam → F}
    {u : ThinIndex → ForceParam → G} {v : ForceParam → G}
    (h : JetClose A f g) (k : JetClose A u v) :
    JetClose A (fun e p => (f e p,u e p)) (fun p => (g p,v p)) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := k
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro δ hd
  filter_upwards [hf δ hd,hg δ hd] with e he he'
  intro h x hx hw
  exact (he h x (lt_min_iff.mp hx).1 hw).pair (he' h x (lt_min_iff.mp hx).2 hw)

lemma jet_same (A : ℝ) {f : ForceParam → F} (hf : Differentiable ℝ f) :
    JetClose A (fun _ => f) f := by
  refine ⟨1,zero_lt_one,fun δ hd => Eventually.of_forall fun _ _ x _ _ =>
    ⟨hf x,hf x,by simpa using hd.le,by simpa using hd.le⟩⟩

lemma jet_thickness (A : ℝ) : JetClose A (fun e _ => e.val) (fun _ => (0:ℝ)) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro δ hd
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with e he
  intro h x _ _
  refine ⟨differentiableAt_const _,differentiableAt_const _,?_,?_⟩
  · simpa [Real.norm_of_nonneg h.1.le] using he.le
  simp [hd.le]
end Dust.Spectral
