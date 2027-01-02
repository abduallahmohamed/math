import Ring.RadialWeight
import Ring.LocalizedLabel

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

variable {u : XY → XY} {k : NNReal} {s : Set XY} {w F G ψ : XY → ℝ} {ε : ℝ}

def labelDrift (u : XY → XY) (ε : ℝ) (F ψ : XY → ℝ) :=
  ∫ p, (fderiv ℝ (deform u) p).det *
    ((diskCutoff p * ψ p / radialWeight ε (deform u p)) * (F (deform u p) * ε))

theorem SmallChange.pull_drift (h : SmallChange u k) (ε : ℝ) (F ψ : XY → ℝ) :
    drift ε F ((diskCutoff ∘ undo u) * (ψ ∘ undo u)) = labelDrift u ε F ψ := by
  have ha : ∀ p ∈ (univ : Set XY), HasFDerivWithinAt (deform u)
      (fderiv ℝ (deform u) p) univ p :=
    fun p _ => (h.forward.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt
  have hm := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    ha h.left.injective.injOn (fun p => (((diskCutoff ∘ undo u) * (ψ ∘ undo u)) p /
      radialWeight ε p) * (F p * ε))
  simpa only [image_univ, h.right.surjective.range_eq, setIntegral_univ, Pi.mul_apply,
    Function.comp_apply, h.left _,smul_eq_mul,abs_of_pos (h.positive _),drift,labelDrift] using hm

def labelPDE (u : XY → XY) (s : Set XY) (w : XY → ℝ) (ε : ℝ) (F G ψ : XY → ℝ) : Prop :=
  cutPair u F G ψ =
    -(2*π*∫ i in s, w i * (ψ i / radialWeight ε (deform u i))) +
    labelDrift u ε F ψ - bandPair u F G ψ ∧
  cutPair u G (-F) ψ = -bandPair u G (-F) ψ

theorem LocalChart.pull_equations (h : LocalChart u k s)
    (hs : MeasurableSet s) (hw : Measurable w) (hp : ∀ i ∈ s, 0 ≤ w i)
    (he : 0 ≤ ε) (he' : ε ≤ 1/24)
    (eq : equations 4 ε F G (fun f => -(2*π*∫ i : s, f (deform u i) ∂labelMass s w)))
    (hψ : ContDiff ℝ 1 ψ) : labelPDE u s w ε F G ψ := by
  constructor
  · rw [h.cut_pair (eq.unweight he he') eq.1 eq.2.1 hψ,h.pull_drift]
    rw [← label_integral hs hw hp (fun i => ψ i / radialWeight ε (deform u i))]
    congr 4
    apply integral_congr_ae
    filter_upwards with i
    simp only [Pi.div_apply, Pi.mul_apply,Function.comp_apply,h.left _,
      diskCutoff_one (h.inside i i.property),one_mul]
  · rw [h.cut_pair eq.2.2.2 eq.2.1 eq.1.neg hψ,zero_sub]

theorem label_pde (h : LocalChart u k s) (hs : MeasurableSet s)
    (hw : Measurable w) (hp : ∀ i ∈ s, 0 ≤ w i) (hint : IntegrableOn w s)
    (he : 0 < ε) (he' : ε ≤ 1/24) (hψ : ContDiff ℝ 1 ψ) :
    let E := physical (labelMass s w) (fun i : s => deform u i)
    labelPDE u s w ε (E (radialPart ε 1 0)) (E (radialPart ε 0 1)) ψ ∧
    labelPDE u s w 0 (E (fun _ => flatX)) (E (fun _ => flatZ)) ψ := by
  have := label_finite hs hint
  obtain ⟨v,z⟩ := physical_poisson (μ := labelMass s w) (by norm_num : (0:ℝ) < 4)
    he (by linarith) (h.forward.continuous.measurable.comp measurable_subtypeVal)
    (fun i => h.image_source i i.property)
  exact ⟨h.pull_equations hs hw hp he.le he' v hψ,
    h.pull_equations hs hw hp le_rfl (by norm_num) z hψ⟩

end Dust.Finite
#print axioms Dust.Finite.label_pde
