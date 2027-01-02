import Ring.TrialBounds

noncomputable section
namespace Dust.Spectral
variable {U : Metric}

private def jetRotation (θ : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := spin θ
    map_add' := by
      intro v w
      ext i
      fin_cases i <;> simp [spin,rotation,Dust.xy] <;> ring
    map_smul' := by
      intro c v
      ext i
      fin_cases i <;> simp [spin,rotation,Dust.xy] <;> ring }

private lemma jet_chain {g f : Space → ℝ} (θ : ℝ) (x : Space) (a : Index)
    (he : ∀ y, g (spin θ y) = f y)
    {A : Space →L[ℝ] ℝ} (hd : HasFDerivAt g A (spin θ x)) :
    (∑ i, liftSpin θ (basis a) i * A (spacePart (basis i))) = partialD a f x := by
  have hh : g ∘ spin θ = f := funext he
  have hs : spacePart (liftSpin θ (basis a)) =
      ∑ i, liftSpin θ (basis a) i • spacePart (basis i) := by
    ext k
    simp [Finset.sum_apply,spacePart,basis,Pi.single_apply]
  rw [partialD,← hh,(hd.comp x (jetRotation θ).hasFDerivAt).fderiv]
  change _ = A (spacePart (liftSpin θ (basis a)))
  rw [hs,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem spin_jet_one (ha : AxialMetric U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j))
    (θ : ℝ) (x : Space) (a b c : Index) :
    (∑ i, ∑ j, ∑ k, liftSpin θ (basis a) i * (liftSpin θ (basis b) j *
      (liftSpin θ (basis c) k * partialD i (fun y => U y j k) (spin θ x)))) =
      partialD a (fun y => U y b c) x := by
  let v := liftSpin θ (basis b)
  let w := liftSpin θ (basis c)
  let g := fun p => ∑ j, ∑ k, v j * (w k * U p j k)
  have he (y : Space) : g (spin θ y) = U y b c := by
    rw [← pairing_basis (U y) b c,← ha θ]
    unfold g pairing
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold v w
    ring
  have hd : HasFDerivAt g (∑ j, ∑ k, v j • (w k •
      fderiv ℝ (fun y => U y j k) (spin θ x))) (spin θ x) :=
    HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ =>
      ((((hu j k).differentiable (by norm_num) _).hasFDerivAt).const_mul (w k)).const_mul (v j)
  simpa only [sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,v,w,partialD]
    using jet_chain θ x a he hd

theorem spin_jet_two (ha : AxialMetric U)
    (hu : ∀ i j, ContDiff ℝ 2 (fun p => U p i j))
    (θ : ℝ) (x : Space) (a b c d : Index) :
    (∑ i, ∑ j, ∑ k, ∑ l, liftSpin θ (basis a) i * (liftSpin θ (basis b) j *
      (liftSpin θ (basis c) k * (liftSpin θ (basis d) l *
      partialD i (partialD j (fun y => U y k l)) (spin θ x))))) =
      partialD a (partialD b (fun y => U y c d)) x := by
  let v := liftSpin θ (basis b)
  let w := liftSpin θ (basis c)
  let z := liftSpin θ (basis d)
  let u := fun j k l => partialD j (fun y => U y k l)
  let g := fun p => ∑ j, ∑ k, ∑ l, v j * (w k * (z l * u j k l p))
  have he (y : Space) : g (spin θ y) = partialD b (fun q => U q c d) y :=
    spin_jet_one ha hu θ y b c d
  have hc (j k l : Index) : ContDiff ℝ 1 (u j k l) :=
    ((hu k l).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hd : HasFDerivAt g (∑ j, ∑ k, ∑ l, v j • (w k • (z l •
      fderiv ℝ (u j k l) (spin θ x)))) (spin θ x) :=
    HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ =>
      HasFDerivAt.fun_sum fun l _ =>
        (((((hc j k l).differentiable one_ne_zero _).hasFDerivAt).const_mul (z l)).const_mul
          (w k)).const_mul (v j)
  simpa only [sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,v,w,z,u,partialD]
    using jet_chain θ x a he hd

end Dust.Spectral
