import Ring.HalfTurn

noncomputable section
open Dust.Finite Real Set
namespace Dust.Spectral

/-- The vacuum variational equation acts continuously and linearly on
continuous paths over the closed half orbit. -/
theorem arc_linear : ∃ L : ArcPath →L[ℝ] ArcPath,
    ∀ (f : ArcPath) (t : ArcTime), (L f) t = vacuumODE t.val (f t) := by
  let A : C(ArcPath × ArcTime, OrbitState) :=
    ⟨fun p => vacuumODE p.2.val (p.1 p.2), by unfold vacuumODE radialA; fun_prop⟩
  refine ⟨{ toFun := A.curry
            map_add' := ?_
            map_smul' := ?_
            cont := A.curry.continuous }, fun _ _ => rfl⟩
  · intro f g
    ext t <;> simp [A, vacuumODE, radialA] <;> ring
  · intro c f
    ext t <;> simp [A, vacuumODE, radialA] <;> ring

end Dust.Spectral
