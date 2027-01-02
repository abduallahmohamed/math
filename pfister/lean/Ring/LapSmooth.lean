import Ring.PointRegularity
noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Set
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 900000

lemma orbit_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {G : E → E}
    (hd : ∀ x, HasDerivAt f (G (f x)) x)
    (hg : ∀ x, ContDiffAt ℝ ∞ G (f x)) : ContDiff ℝ ∞ f := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    rw [show deriv f = G ∘ f from funext fun x => (hd x).deriv]
    exact contDiff_iff_contDiffAt.mpr fun x =>
      ((hg x).of_le (by simp)).comp x ih.contDiffAt

def velocity (X : XY → XY) (x : XY) : XY :=
  (turnD (fun y => (X y).1) x,turnD (fun y => (X y).2) x)

theorem second_orbit {X : XY → XY} (hx : ContDiff ℝ 2 X) (r : ℝ)
    (G : XY → XY)
    (hd : ∀ θ, turnAccel X (turnXY θ (r,0)) = G (X (turnXY θ (r,0))))
    (hg : ∀ θ, ContDiffAt ℝ ∞ G (X (turnXY θ (r,0)))) :
    ContDiff ℝ ∞ (fun θ => X (turnXY θ (r,0))) := by
  let f := fun θ => (X (turnXY θ (r,0)),velocity X (turnXY θ (r,0)))
  let H := fun p : XY × XY => (p.2,G p.1)
  have hh : ∀ θ, ContDiffAt ℝ ∞ H (f θ) := fun θ =>
    contDiffAt_snd.prodMk ((hg θ).comp (f := Prod.fst) (f θ) contDiffAt_fst)
  have hf (θ : ℝ) : HasDerivAt f (H (f θ)) θ := by
    change HasDerivAt f (velocity X (turnXY θ (r,0)),G (X (turnXY θ (r,0)))) θ
    rw [← hd]
    exact ((turnD_lap (hx.fst.of_le (by norm_num)) r θ).prodMk
      (turnD_lap (hx.snd.of_le (by norm_num)) r θ)).prodMk
        ((turnD_lap (turnD_c1 hx.fst) r θ).prodMk (turnD_lap (turnD_c1 hx.snd) r θ))
  exact (orbit_smooth hf hh).fst

end Dust.Spectral
