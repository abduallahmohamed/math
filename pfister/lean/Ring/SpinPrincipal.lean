import Ring.SpinJet
import Ring.SpinSum
import Ring.PrincipalTrace

noncomputable section
open scoped Matrix
namespace Dust.Spectral

private def jetPair (θ : ℝ) (a b : Index) (f : Index → Index → ℝ) :=
  spinSum θ a fun i => spinSum θ b (f i)

private lemma jetPair_frame (θ : ℝ) (a b : Index) (M : Tensor) :
    ((spinFrame θ)ᵀ * (M * spinFrame θ)) a b = jetPair θ a b M := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,spinFrame,Matrix.of_apply,jetPair,spinSum]
  simp_rw [mul_comm (M _ _) (liftSpin θ (basis b) _)]

private lemma jetPair_linear (θ : ℝ) (a b : Index) (c : Index → ℝ)
    (F : Index → Index → Index → ℝ) :
    jetPair θ a b (fun i j => ∑ l, c l * F l i j) =
      ∑ l, c l * jetPair θ a b (F l) := by
  simp only [jetPair,spinSum,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l i => ∑ j, c l *
    (liftSpin θ (basis a) i * (liftSpin θ (basis b) j * F l i j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma jetPair_dot (θ : ℝ) (f g : Index → Index → ℝ) :
    (∑ a, ∑ b, jetPair θ a b f * jetPair θ a b g) = ∑ i, ∑ j, f i j * g i j := by
  rw [Finset.sum_comm]
  simp only [jetPair,spinSum_dot]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => spinSum_dot θ (f i) (g i)

theorem metricTraceD2_axial {U I : Metric} (ha : AxialMetric U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j)) (hi : AxialMetric I) :
    AxialMetric (fun x b c => metricTraceD2 U (I x) b c x) := by
  apply axial_iff_frame.mpr
  intro θ x
  ext b c
  let H := fun i j k l => partialD i (partialD j (fun y => U y k l)) (spin θ x)
  let D := fun i j => jetPair θ b c (H i j)
  have hD (a l : Index) : jetPair θ a l D = partialD a (partialD l (fun y => U y b c)) x := by
    simpa only [jetPair,D,H,spinSum,Finset.mul_sum] using spin_jet_two ha hu θ x a l b c
  have hI (a l : Index) : jetPair θ a l (I (spin θ x)) = I x a l := by
    rw [← jetPair_frame,axial_iff_frame.mp hi θ x]
  refine (jetPair_frame θ b c (Matrix.of fun m n =>
    metricTraceD2 U (I (spin θ x)) m n (spin θ x))).trans ?_
  change jetPair θ b c (fun k l => ∑ i, ∑ j, I (spin θ x) i j * H i j k l) =
    ∑ a, ∑ l, I x a l * partialD a (partialD l (fun y => U y b c)) x
  have hsum := jetPair_linear θ b c (fun _ => 1)
    (fun i k l => ∑ j, I (spin θ x) i j * H i j k l)
  simp only [one_mul] at hsum
  refine hsum.trans ?_
  simp_rw [← hI,← hD]
  refine Eq.trans ?_ (jetPair_dot θ (I (spin θ x)) D).symm
  exact Finset.sum_congr rfl fun i _ => jetPair_linear θ b c (I (spin θ x) i) (H i)

end Dust.Spectral
