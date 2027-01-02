import Ring.CompleteFlow
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real
namespace Dust
variable {F : Fields} {T : Tube}

lemma axial_spin (x : Space) (θ : ℝ) :
    axial (spin θ x) = liftSpin θ (axial x) := by
  ext i
  fin_cases i <;> simp [axial, spin, liftSpin, xy, rotation, spacePart] <;> ring

lemma projected_base (a : Disk) (θ : ℝ)
    (hs : ∀ θ, ∀ x ∈ F.support, F.u (spin θ x) = liftSpin θ (F.u x))
    (hb : T.point a 0 ∈ F.support) :
    projected F T a θ = projected F T a 0 ∧ F.u (T.point a θ) 0 = F.u (T.point a 0) 0 := by
  unfold projected
  rw [flow_rotation a θ hs hb]
  refine ⟨?_,rfl⟩
  ext i
  fin_cases i <;> simp
  linear_combination F.u (T.point a 0) 1 * cos_sq_add_sin_sq θ

structure SliceStar (F : Fields) (T : Tube) : Prop extends F.Equations where
  isolated : F.Isolated
  symmetry : ∀ θ x v w, pairing (F.g (spin θ x)) (liftSpin θ v) (liftSpin θ w) =
    pairing (F.g x) v w
  densitySymm : ∀ θ x, F.rho (spin θ x) = F.rho x
  flowSymm : ∀ θ, ∀ x ∈ F.support, F.u (spin θ x) = liftSpin θ (F.u x)
  interior : ∀ x, 0 < F.rho x ↔ ∃ a θ, radiusSq a < 1 ∧ T.point a θ = x
  momentum : ∃ L : ℝ, 0 < L ∧ ∀ a, radiusSq a ≤ 1 →
    let x := T.point a 0
    pairing (F.g x) (F.u x) (axial x) = L
  circulation : ∀ a, radiusSq a ≤ 1 → projected F T a 0 =
    F.u (T.point a 0) 0 • fderiv ℝ T.X a (T.turn a)

theorem SliceStar.star (h : SliceStar F T) : Star F T := by
  have ht := closedTube_of_interior h.interior
  have hb (a : Disk) (ha : radiusSq a ≤ 1) : T.point a 0 ∈ F.support :=
    (ht _).mpr ⟨a,0,ha,rfl⟩
  have hc (a : Disk) (ha : radiusSq a ≤ 1) (θ : ℝ) : projected F T a θ =
      F.u (T.point a θ) 0 • fderiv ℝ T.X a (T.turn a) := by
    obtain ⟨h₁,h₂⟩ := projected_base a θ h.flowSymm (hb a ha)
    rw [h₁,h₂,h.circulation a ha]
  refine ⟨h.toEquations,h.isolated,h.symmetry,h.densitySymm,h.flowSymm,h.interior,
    ht,?_,hc,complete_of_interior (fun i => (h.smoothVelocity i).continuous)
      h.future h.flowSymm h.interior hc⟩
  obtain ⟨L,hL,hp⟩ := h.momentum
  refine ⟨L,hL,?_⟩
  intro x hx
  obtain ⟨a,θ,ha,rfl⟩ := (ht x).mp hx
  rw [← spin_base T a θ,h.flowSymm θ _ (hb a ha),axial_spin,h.symmetry]
  exact hp a ha

theorem slice_iff : StationaryDustTorus ↔ ∃ F T, SliceStar F T := by
  constructor
  · rintro ⟨F,T,h⟩
    refine ⟨F,T,h.toEquations,h.isolated,h.symmetry,h.densitySymm,h.flowSymm,h.interior,
      ?_,fun a ha => h.circulation a ha 0⟩
    obtain ⟨L,hL,hp⟩ := h.momentum
    exact ⟨L,hL,fun a ha => hp _ ((h.closedTube _).mpr ⟨a,0,ha,rfl⟩)⟩
  · rintro ⟨F,T,h⟩
    exact ⟨F,T,h.star⟩
end Dust
