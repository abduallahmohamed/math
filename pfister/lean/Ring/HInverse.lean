import Ring.HVal
import Ring.Bootstrap

noncomputable section
open Filter Topology Dust.Bootstrap
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000

private abbrev Entries := Index → Index → HVal

private def pack {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Index → Entries →L[ℝ] Entries →L[ℝ] F) :
    Entries →L[ℝ] Entries →L[ℝ] (Index → F) := by
  let T : Entries →ₗ[ℝ] Entries →L[ℝ] (Index → F) :=
    { toFun := fun A => ContinuousLinearMap.pi fun i => B i A
      map_add' := by intro A C; ext X i; simp
      map_smul' := by intro c A; ext X i; simp }
  exact T.mkContinuous ‖B‖ fun A => ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun X => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      ((B i).le_opNorm₂ A X).trans (by gcongr; exact norm_le_pi_norm B i)

private def slotH (i j : Index) : Entries →L[ℝ] HVal :=
  (ContinuousLinearMap.proj j : (Index → HVal) →L[ℝ] HVal).comp (.proj i)

/-- Left multiplication by -flat * A. The flat matrix is diagonal. -/
private def hPerturb : Entries →L[ℝ] Entries →L[ℝ] Entries :=
  pack fun i => pack fun j => (-Dust.flat i i) •
    ∑ k : Index, ((ContinuousLinearMap.compL ℝ Entries HVal HVal).flip
      (slotH k j)).comp (hMul.comp (slotH i k))

private lemma hPerturb_apply (A X : Entries) (i j : Index) :
    hPerturb A X i j = (-Dust.flat i i) • ∑ k : Index, hMul (A i k) (X k j) := by
  unfold hPerturb pack
  simp [slotH]

def hInverse (A : Index → Index → HVal) : Index → Index → HVal :=
  solve (hPerturb A) (fun i j => hConst (Dust.flat i j))

@[simp] theorem hInverse_zero : hInverse 0 = fun i j => hConst (Dust.flat i j) := by
  simp [hInverse,solve]

private lemma read_equation (A : Entries) (ha : ‖hPerturb A‖ < 1)
    (x : Space) (g : Tensor) (hg : ∀ i j, hRead x (A i j) = (g i j : ℂ)) (i j : Index) :
    hRead x (hInverse A i j) + (Dust.flat i i : ℂ) *
      (∑ k, (g i k : ℂ) * hRead x (hInverse A k j)) = (Dust.flat i j : ℂ) := by
  have he : (1 - hPerturb A) (hInverse A) = fun i j => hConst (Dust.flat i j) :=
    solve_eq ha _
  have hi := congrArg (fun X : Entries => hRead x (X i j)) he
  simp only [sub_apply, one_apply_eq_self, Pi.sub_apply, hPerturb_apply,
    map_sub,map_smul,map_sum,hRead_mul,hg,hRead_const,Complex.real_smul,
    Complex.ofReal_neg,neg_mul,sub_neg_eq_add] at hi
  exact hi

private lemma real_inverse {M : Tensor} {X : Matrix Index Index ℂ}
    (he : Complex.ofRealHom.mapMatrix M * X = 1) :
    X = Complex.ofRealHom.mapMatrix (M⁻¹) := by
  let Y := X.map Complex.re
  have hY : M * Y = 1 := by
    ext i j
    have h := congrArg (fun P : Matrix Index Index ℂ => (P i j).re) he
    simpa [Y,Matrix.mul_apply,Matrix.one_apply,Complex.re_sum,RingHom.mapMatrix_apply,apply_ite Complex.re] using h
  have hM : M * M⁻¹ = 1 := by rw [Matrix.inv_eq_right_inv hY,hY]
  exact Matrix.right_inv_eq_right_inv he (by rw [← map_mul,hM,map_one])

private lemma hInverse_eval (A : Entries) (ha : ‖hPerturb A‖ < 1)
    (x : Space) (g : Tensor) (hg : ∀ i j, hRead x (A i j) = (g i j : ℂ)) :
    ∀ i j, hRead x (hInverse A i j) = ((Matrix.of Dust.flat + g)⁻¹ i j : ℂ) := by
  let X : Matrix Index Index ℂ := Matrix.of fun i j => hRead x (hInverse A i j)
  let D : Tensor := Matrix.of Dust.flat
  let C : Tensor →+* Matrix Index Index ℂ := Complex.ofRealHom.mapMatrix
  have hd : D * D = 1 := by
    ext i j
    simp [D,Matrix.mul_apply,Dust.flat,Matrix.one_apply]
    split_ifs <;> simp_all
  have he : X + C D * (C g * X) = C D := by
    ext i j
    have h := read_equation A ha x g hg i j
    simpa [X,C,D,Matrix.mul_apply,RingHom.mapMatrix_apply,Dust.flat,apply_ite Complex.ofReal] using h
  have hmul : C (D + g) * X = 1 := by
    have hh := congrArg (C D * ·) he
    rw [mul_add,← mul_assoc,← map_mul,hd,map_one,one_mul] at hh
    rw [map_add,add_mul]
    exact hh
  intro i j
  exact congrArg (fun M : Matrix Index Index ℂ => M i j) (real_inverse hmul)

theorem hInverse_spec :
    ∀ᶠ A in 𝓝 (0 : Index → Index → HVal), ContDiffAt ℝ ∞ hInverse A ∧
      ∀ (x : Space) (g : Tensor), (∀ i j, hRead x (A i j) = (g i j : ℂ)) →
        ∀ i j, hRead x (hInverse A i j) = ((Matrix.of Dust.flat + g)⁻¹ i j : ℂ) := by
  filter_upwards [hPerturb.continuous.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖hPerturb 0‖ < 1 by simp))] with A ha
  exact ⟨solve_contDiffAt hPerturb.contDiff.contDiffAt contDiffAt_const ha,hInverse_eval A ha⟩

end Dust.Spectral.Spatial
#print axioms Dust.Spectral.Spatial.hInverse_spec
#print axioms Dust.Spectral.Spatial.hInverse_zero
