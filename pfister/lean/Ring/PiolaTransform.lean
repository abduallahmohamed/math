import Ring.Field
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Filter Topology
namespace Dust.Spectral

open scoped Matrix
private def detRows : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Space) ℝ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap,
    Continuous.matrix_det (A := fun x : Fin 3 → Space => Matrix.of x) continuous_id⟩

private lemma det_update_row {A B : Matrix (Fin 3) (Fin 3) ℝ} (hi : A * B = 1)
    (i : Fin 3) (v : Space) :
    (A.updateRow i v).det = (∑ j, v j * B j i) * A.det := by
  let c := v ᵥ* B
  have he : (∑ k, c k • A k) = v := by
    rw [show (∑ k, c k • A k) = c ᵥ* A from (Matrix.vecMul_eq_sum _ _).symm]
    exact (Matrix.vecMul_vecMul _ _ _).trans (by rw [mul_eq_one_comm.mp hi,Matrix.vecMul_one])
  calc
    _ = (A.updateRow i (∑ k, c k • A k)).det := by rw [he]
    _ = _ := Matrix.det_updateRow_sum A i c

private abbrev EndSpace := Space →L[ℝ] Space
private abbrev basis3 := Pi.basisFun ℝ (Fin 3)

private def coordRows : EndSpace →L[ℝ] (Fin 3 → Space) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ Space (basis3 j))

private lemma jacobi {A : Space → EndSpace} {q : Space}
    (hd : DifferentiableAt ℝ A q) {B : Space →ₗ[ℝ] Space}
    (hi : (A q).toLinearMap ∘ₗ B = LinearMap.id) :
    DifferentiableAt ℝ (fun x => (A x).det) q ∧
    ∀ v, fderiv ℝ (fun x => (A x).det) q v =
      LinearMap.trace ℝ Space ((fderiv ℝ A q v).toLinearMap ∘ₗ B) * (A q).det := by
  have h := (detRows.hasFDerivAt (coordRows (A q))).comp q
    (coordRows.hasFDerivAt.comp q hd.hasFDerivAt)
  have hmat (L : EndSpace) : Matrix.of (coordRows L) =
      LinearMap.toMatrix basis3 basis3 L.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    rfl
  have he : (fun x => (A x).det) = detRows ∘ (coordRows ∘ A) := by
    ext x
    change LinearMap.det (A x).toLinearMap = (Matrix.of (coordRows (A x))).det
    rw [hmat, LinearMap.det_toMatrix]
  have hinv : Matrix.of (coordRows (A q)) * LinearMap.toMatrix basis3 basis3 B = 1 := by
    rw [hmat, ← LinearMap.toMatrix_comp, hi, LinearMap.toMatrix_id]
  rw [he]
  refine ⟨h.differentiableAt,fun v => ?_⟩
  rw [h.fderiv,ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, ((Matrix.of (coordRows (A q))).updateRow i
    (coordRows (fderiv ℝ A q v) i)).det) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ basis3,LinearMap.toMatrix_comp basis3 basis3 basis3,
    ← hmat,Matrix.trace,Finset.sum_mul]
  simp only [det_update_row hinv,Matrix.diag_apply,Matrix.mul_apply]
  rw [hmat (A q),LinearMap.det_toMatrix]
  rfl

/-- Piola's identity for a local diffeomorphism, in contravariant form.
The signed determinant is allowed to be negative. -/
theorem piola_transform {P J V : Space → Space} {q : Space}
    (hp : ContDiffAt ℝ 2 P q) (hi : (fderiv ℝ P q).det ≠ 0)
    (hj : DifferentiableAt ℝ J (P q)) (hv : DifferentiableAt ℝ V q)
    (he : (fun p => (fderiv ℝ P p).det • J (P p)) =ᶠ[𝓝 q]
      (fun p => fderiv ℝ P p (V p))) :
    LinearMap.trace ℝ Space (fderiv ℝ V q).toLinearMap =
      (fderiv ℝ P q).det * LinearMap.trace ℝ Space (fderiv ℝ J (P q)).toLinearMap := by
  let A := fderiv ℝ P
  let E := LinearMap.equivOfDetNeZero (A q).toLinearMap hi
  let B := E.symm.toLinearMap
  have hl : (A q).toLinearMap ∘ₗ B = LinearMap.id := LinearMap.ext E.apply_symm_apply
  have hr : B ∘ₗ (A q).toLinearMap = LinearMap.id := LinearMap.ext E.symm_apply_apply
  have hd : DifferentiableAt ℝ A q :=
    (hp.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hp' := hp.differentiableAt (by norm_num)
  obtain ⟨hd',htr⟩ := jacobi hd hl
  have hdv : (A q).det • B (J (P q)) = V q := by
    rw [← map_smul,show (A q).det • J (P q) = A q (V q) from he.eq_of_nhds]
    exact E.symm_apply_apply _
  let D := fderiv ℝ (fun x => (A x).det) q
  let U := fderiv ℝ J (P q)
  let W := fderiv ℝ V q
  let Z := fderiv ℝ A q
  have hm : (A q).det • U.toLinearMap + (D.toLinearMap ∘ₗ B).smulRight (J (P q)) =
      (A q).toLinearMap ∘ₗ W.toLinearMap ∘ₗ B + (Z (V q)).toLinearMap ∘ₗ B := by
    apply LinearMap.ext
    intro x
    have hh := he.fderiv_eq (𝕜:=ℝ)
    change fderiv ℝ (fun p => (A p).det • (J ∘ P) p) q = fderiv ℝ (fun p => A p (V p)) q at hh
    rw [fderiv_fun_smul hd' (hj.comp q hp'),fderiv_comp q hj hp',fderiv_clm_apply hd hv] at hh
    have hy := DFunLike.congr_fun hh (B x)
    change (A q).det • U (A q (B x)) + D (B x) • J (P q) =
      A q (W (B x)) + Z (B x) (V q) at hy
    have hs : Z (B x) (V q) = Z (V q) (B x) :=
      hp.isSymmSndFDerivAt (by simp) _ _
    rw [show A q (B x) = x from E.apply_symm_apply _,hs] at hy
    exact hy
  have ht := congrArg (LinearMap.trace ℝ Space) hm
  rw [map_add,map_smul,LinearMap.trace_smulRight,map_add,LinearMap.trace_comp_comm',
    LinearMap.comp_assoc,hr,LinearMap.comp_id,smul_eq_mul] at ht
  have hcancel : (D.toLinearMap ∘ₗ B) (J (P q)) =
      LinearMap.trace ℝ Space ((Z (V q)).toLinearMap ∘ₗ B) := by
    rw [← hdv]
    change D (B (J (P q))) = _
    rw [show D (B (J (P q))) = _ from htr _,map_smul]
    change _ = LinearMap.trace ℝ Space
      ((A q).det • ((Z (B (J (P q)))).toLinearMap ∘ₗ B))
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [hcancel] at ht
  exact (add_right_cancel ht).symm

end Dust.Spectral
