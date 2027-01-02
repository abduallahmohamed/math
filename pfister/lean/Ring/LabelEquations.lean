import Ring.PhysicalPoisson
import Ring.Pullback

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite

def labelPair (X Y : XY → XY) (F G ψ : XY → ℝ) :=
  ∫ p, |(fderiv ℝ X p).det| *
      (F (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (1,0)) +
       G (X p) * fderiv ℝ ψ p (fderiv ℝ Y (X p) (0,1)))

def labelSystem (X Y : XY → XY) (ε : ℝ) (F G ψ : XY → ℝ) (b : ℝ) : Prop :=
  labelPair X Y (liftRadius ε F) (liftRadius ε G) ψ = b ∧
  labelPair X Y G (-F) ψ = 0

variable {X Y : XY → XY} {ψ : XY → ℝ} {R ε : ℝ} {t s : Set XY} {w : XY → ℝ}

theorem label_equations (hs : MeasurableSet s) (hw : Measurable w)
    (hp : ∀ i ∈ s, 0 ≤ w i) (hint : IntegrableOn w s)
    (hl : Function.LeftInverse Y X) (hr : Function.RightInverse Y X)
    (hx : ContDiff ℝ 1 X) (hy : ContDiff ℝ 1 Y)
    (hR : 0 < R) (he : 0 < ε) (hε : ε*R ≤ 1/6)
    (hb : ∀ i ∈ s, X i ∈ closedRegion R)
    (ht : ∀ i ∈ t, (X i).1^2+(X i).2^2 < R^2)
    (hψ : ContDiff ℝ 1 ψ) (hz : ∀ i ∉ t, ψ i = 0) :
    let F := physical (labelMass s w) (fun i : s => X i)
    let b := -(2*π*∫ i in s, w i * ψ i)
    labelSystem X Y ε (F (radialPart ε 1 0)) (F (radialPart ε 0 1)) ψ b ∧
    labelSystem X Y 0 (F (fun _ => flatX)) (F (fun _ => flatZ)) ψ b := by
  have := label_finite hs hint
  obtain ⟨u,v⟩ := physical_poisson (μ := labelMass s w) hR he hε
    (hx.continuous.measurable.comp measurable_subtypeVal) (fun i => hb i i.property)
  obtain ⟨hf,hf0⟩ := pullback_support hr hy hψ hz
  have htest : ∀ q : XY, R^2 ≤ q.1^2+q.2^2 → (ψ ∘ Y) q = 0 := by
    intro q hq
    apply hf0
    rintro ⟨i,hi,rfl⟩
    exact (ht i hi).not_ge hq
  have hsource : (∫ i : s, (ψ ∘ Y) (X i) ∂labelMass s w) = ∫ i in s, w i * ψ i := by
    simp only [Function.comp_apply, hl _]
    exact label_integral hs hw hp ψ
  have h (F G : XY → ℝ) : labelPair X Y F G ψ = ∫ p, gradientPair F G (ψ ∘ Y) p :=
    (pullback_global hl hr hx hy hψ F G).symm
  dsimp only [labelSystem]
  rw [h,h,h,h,← hsource]
  exact ⟨⟨u.2.2.1 _ hf htest,u.2.2.2 _ hf htest⟩,
    ⟨v.2.2.1 _ hf htest,v.2.2.2 _ hf htest⟩⟩

end Dust.Finite
#print axioms Dust.Finite.label_equations
