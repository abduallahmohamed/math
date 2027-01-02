import Ring.FiniteFrechet

/-! Two independent parameters on the disk of radius two. The first expands
the disk and the second changes its constant weight. -/
noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

def roundBase (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1/8) : Base ε 2 (1/2) 1 where
  X := id
  w := fun _ => 1
  hx := measurable_id
  hw := measurable_const
  wb := by simp
  radii := by
    intro p hp
    have h : |p 0| ≤ 2 := (PiLp.norm_apply_le p 0).trans (mem_ball_zero_iff.mp hp).le
    have h' := mul_le_mul_of_nonneg_left h he.le
    have hh : |ε * p 0| ≤ ε*2 := by rwa [abs_mul,abs_of_pos he]
    simp only [id_eq]
    constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2]
  stretch := by norm_num

def scaling : Family (ℝ × ℝ) 2 2 1 where
  V := { toFun := fun y p => y.1 • p
         map_add' := by intros; ext; simp [add_mul]
         map_smul' := by intros; ext; simp [mul_assoc] }
  g := { toFun := fun y _ => y.2
         map_add' := by intros; rfl
         map_smul' := by intros; rfl }
  hv := fun _ => measurable_const.smul measurable_id
  hg := fun _ => measurable_const
  vb := by
    intro y hy q hq
    change |(y.1 • q) 0| ≤ 2
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    rw [Prod.norm_def] at hy
    exact (mul_le_of_le_one_left (abs_nonneg _) (max_le_iff.mp hy).1).trans
      ((PiLp.norm_apply_le q 0).trans (mem_ball_zero_iff.mp hq).le)
  lip := by
    intro y hy p _ q _
    change ‖y.1 • p-y.1 • q‖ ≤ 2*‖p-q‖
    rw [← smul_sub, norm_smul]
    rw [Prod.norm_def] at hy
    exact mul_le_mul_of_nonneg_right ((max_le_iff.mp hy).1.trans (by norm_num)) (norm_nonneg _)
  gb := by
    intro y hy _ _
    rw [Prod.norm_def] at hy
    exact (max_le_iff.mp hy).2

theorem scaling_test {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8) :
    ∃ (F : ℝ × ℝ → Lp ℝ 2 (diskMeasure 2)) (A : (ℝ × ℝ) →L[ℝ] Lp ℝ 2 (diskMeasure 2)),
      (∀ᶠ y in 𝓝 (0:ℝ × ℝ), ∀ᵐ p ∂diskMeasure 2,
        F y p = ∫ q in ball 0 2, kernel ε 1 0 (fun z => z + y.1 • z) (fun _ => 1+y.2) p q) ∧
      A (0,1) = F 0 ∧ HasFDerivAt F A 0 := by
  obtain ⟨F,A,hF,hA,hD⟩ := finite_frechet (roundBase ε he he') scaling he
    (by linarith) (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num) zero_le_one
  refine ⟨F,A,hF,?_,hD⟩
  apply Lp.ext
  filter_upwards [hA (0,1),hF.self_of_nhds] with p hp hq
  rw [hp,hq]
  simp [differential, perturbed, roundBase, scaling, linearResponse, kernel]
end Dust.Finite
#print axioms Dust.Finite.scaling_test
