import Ring.ForceLevels
noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
open ForceLevels
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : XY → E} {f : XY → F}

theorem dir_product (v : XY) (hg : Differentiable ℝ g) (hf : Differentiable ℝ f) :
    dir v (fun p => (g p,f p)) = fun p => (dir v g p,dir v f p) := by
  funext p
  unfold dir
  rw [((hg p).hasFDerivAt.prodMk (hf p).hasFDerivAt).fderiv]
  rfl

theorem lap_product (k : ℕ) (hg : ContDiff ℝ (↑(2*k : ℕ)) g)
    (hf : ContDiff ℝ (↑(2*k : ℕ)) f) :
    lap^[k] (fun p => (g p,f p)) = fun p => (lap^[k] g p,lap^[k] f p) := by
  induction k generalizing g f with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at hg hf
    have aux {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : XY → V}
        (hu : ContDiff ℝ (↑(2*k+2 : ℕ)) u) (v : XY) :
        ContDiff ℝ (↑(2*k+1 : ℕ)) (dir v u) :=
      (hu.fderiv_right (by simp [add_assoc,one_add_one_eq_two])).clm_apply contDiff_const
    have hl {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : XY → V}
        (hu : ContDiff ℝ (↑(2*k+2 : ℕ)) u) : ContDiff ℝ (↑(2*k : ℕ)) (lap u) := by
      have h (v : XY) : ContDiff ℝ (↑(2*k : ℕ)) (dir v (dir v u)) :=
        ((aux hu v).fderiv_right (by simp)).clm_apply contDiff_const
      exact (h _).add (h _)
    have h (v : XY) : dir v (dir v (fun p => (g p,f p))) =
        fun p => (dir v (dir v g) p,dir v (dir v f) p) := by
      rw [dir_product v (hg.differentiable (by simp)) (hf.differentiable (by simp))]
      exact dir_product v ((aux hg v).differentiable (by simp)) ((aux hf v).differentiable (by simp))
    have he : lap (fun p => (g p,f p)) = fun p => (lap g p,lap f p) := by
      unfold lap
      rw [h,h]
      rfl
    simp only [Function.iterate_succ_apply,he]
    exact ih (hl hg) (hl hf)

end Dust.Spectral.Spatial
