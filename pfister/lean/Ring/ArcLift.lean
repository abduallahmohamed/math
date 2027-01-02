import Ring.ArcStable

noncomputable section
open Dust.Finite
namespace Dust.Spectral

/-- Lift the time-dependent position coefficient to a first-order system on paths. -/
theorem arc_lift (A : ArcTime → (XY →L[ℝ] XY)) (hc : Continuous A) :
    ∃ M : ArcPath →L[ℝ] ArcPath, ∀ (f : ArcPath) (t : ArcTime),
      M f t = ((f t).2,A t (f t).1) := by
  let B : C(ArcPath × ArcTime, OrbitState) :=
    ⟨fun p => ((p.1 p.2).2,A p.2 (p.1 p.2).1), by fun_prop⟩
  refine ⟨{ toFun := B.curry
            map_add' := ?_
            map_smul' := ?_
            cont := B.curry.continuous }, fun _ _ => rfl⟩
  · intro f g
    exact ContinuousMap.ext fun t => Prod.ext rfl (map_add (A t) (f t).1 (g t).1)
  · intro c f
    exact ContinuousMap.ext fun t => Prod.ext rfl (map_smul (A t) c (f t).1)

/-- A uniform bound on the position coefficient suffices for stability. -/
theorem arc_lift_stable :
    ∃ J : ArcPath →L[ℝ] ArcPath,
      (∀ (f : ArcPath) (t : ArcTime), (J f) t = ∫ s in (0:ℝ)..t.val, pathExtend f s) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ A : ArcTime → (XY →L[ℝ] XY), Continuous A →
        (∀ (t : ArcTime) (v : XY), ‖A t v - (vacuumODE t.val (v,0)).2‖ ≤ δ * ‖v‖) →
        ∃ M : ArcPath →L[ℝ] ArcPath, (∀ (f : ArcPath) (t : ArcTime),
          M f t = ((f t).2,A t (f t).1)) ∧ (arcSystem J M).IsInvertible := by
  obtain ⟨J,hJ,δ,hδ,h⟩ := arc_stable
  refine ⟨J,hJ,δ,hδ,?_⟩
  intro A hc ha
  obtain ⟨M,hM⟩ := arc_lift A hc
  refine ⟨M,hM,h M ?_⟩
  intro f t
  rw [hM,Prod.norm_def]
  change max ‖(f t).2 - (f t).2‖ ‖A t (f t).1 - (vacuumODE t.val ((f t).1,0)).2‖ ≤ _
  rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  exact (ha t (f t).1).trans (mul_le_mul_of_nonneg_left (by
    rw [Prod.norm_def (f t)]
    exact le_max_left _ _) hδ.le)

end Dust.Spectral
