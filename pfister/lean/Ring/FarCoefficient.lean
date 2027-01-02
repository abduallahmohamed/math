import Ring.LimitMass
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

open MeasureTheory

def farCoeff (B : Metric) : Tensor := fun i j => -(∫ x, B x i j) / (4*π)

def farMass (B : Metric) : ℝ := (∑ i : Fin 3, farCoeff B i.succ i.succ) / 6

def sourceLimit (ε : ℝ) (W : XY → XY) : Metric :=
  fun x i j => if i = j then -8 * π * limitDensity ε W x else 0

theorem farCoeff_limit (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W) (i j : Index) :
    farCoeff (sourceLimit ε W) i j = if i = j then 2*π else 0 := by
  by_cases h : i = j
  · simp only [farCoeff,sourceLimit,ite_eq_left h,integral_const_mul,limit_mass he hw]
    field_simp
    ring
  simp [farCoeff,sourceLimit,h]

theorem farMass_limit (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W) :
    farMass (sourceLimit ε W) = π := by
  simp [farMass,farCoeff_limit he hw]
  ring

theorem farMass_positive (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {B : ℝ → Metric}
    (hb : ∀ i : Fin 3, Tendsto (fun d => ∫ x, B d x i.succ i.succ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, sourceLimit ε W x i.succ i.succ))) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < farMass (B d) := by
  have ht : Tendsto (fun d => farMass (B d)) (𝓝[>] (0:ℝ)) (𝓝 (farMass (sourceLimit ε W))) := by
    unfold farMass farCoeff
    exact (tendsto_finsetSum _ fun i _ => (hb i).neg.div_const _).div_const _
  rw [farMass_limit he hw] at ht
  exact ht.eventually (lt_mem_nhds pi_pos)

def FarExpansion (u B : Metric) : Prop :=
  ∀ i j, Tendsto (fun x => radial x * u x i j) (comap radial atTop)
      (𝓝 (farCoeff B i j)) ∧ ∀ k : Fin 3, Tendsto (fun x =>
        radial x ^ 2 * partialD k.succ (fun y => u y i j) x +
          farCoeff B i j * (x k / radial x)) (comap radial atTop) (𝓝 0)

theorem isolated_of_expansion {u B : Metric} (hd : 0 < δ)
    (hm : 0 < farMass B) (hu : FarExpansion u B)
    (hg : ∀ x i j, f.g x i j = Dust.flat i j + δ^2 * u x i j)
    (hs : ∀ i j, Differentiable ℝ (fun x => u x i j)) : f.Isolated := by
  refine ⟨δ^2 • farCoeff B,?_,?_⟩
  · simp only [Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]
    exact mul_pos (sq_pos_of_pos hd) hm
  intro i j
  constructor
  · simp only [hg,add_sub_cancel_left,Matrix.smul_apply,smul_eq_mul]
    exact ((hu i j).1.const_mul (δ^2)).congr' (Eventually.of_forall fun _ => mul_left_comm _ _ _)
  intro k
  have h (x : Space) : partialD k.succ (fun y => f.g y i j) x =
      δ^2 * partialD k.succ (fun y => u y i j) x := by
    simp only [hg,partialD]
    rw [(((hs i j x).hasFDerivAt.const_mul (δ^2)).const_add (Dust.flat i j)).fderiv]
    rfl
  simp only [h,Matrix.smul_apply,smul_eq_mul]
  have ht := ((hu i j).2 k).const_mul (δ^2)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with x
  ring

theorem sourceLimit_eq (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (L : ℝ) (V : XY → XY) (H : XY → Tensor) (x : Space) (i j : Index) :
    let a := sectionAt ε (revolve ε (undo W) x)
    sourceLimit ε W x i j =
      scaledMatter 0 (radiusAt ε W a) L ε (areaAt W a) (density a) (V a) (H a) i j := by
  intro a
  change (if i = j then -8 * π * limitLabel ε W a else 0) = _
  by_cases h : rad a < 1
  · have hr : 0 < radiusAt ε W a := meridian_positive hw he (by linarith)
    rw [matter_zero hr]
    have hl (k : Index) : lower RelMotion.flat (basis 0) k = if k = 0 then -1 else 0 := by
      fin_cases k <;> simp [lower,flat_eq,Dust.flat,basis,Pi.single_apply]
    rw [matterRhs,hl,hl,flat_eq]
    unfold limitLabel
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        simp [Dust.flat]
        ring
      simp [Dust.flat,Ne.symm hj,hj]
    by_cases hij : i = j
    · subst j
      simp [Dust.flat,hi]
      ring
    simp [Dust.flat,hi,hij]
  have hz : density a = 0 := normalizedWeight_spec.1.vacuum _ (le_of_not_gt h)
  simp [scaledMatter,matterRhs,scaledDensity,limitLabel,hz]
end Dust.Spectral
