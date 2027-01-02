import Ring.ChartStar
noncomputable section
open Real Filter Topology Matrix
namespace Dust.Spectral
set_option maxHeartbeats 2200000
variable {f : Dust.Fields}

private lemma spatial_sum (v : Vec) : spacePart v = ∑ i, v i • spacePart (basis i) := by
  ext i
  simp [spacePart,basis,Pi.single_apply,Finset.sum_apply]

private lemma dir_sum (q : Space → ℝ) (x : Space) (v : Vec) :
    fderiv ℝ q x (spacePart v) = ∑ i, v i * partialD i q x := by
  rw [spatial_sum,map_sum]
  simp [partialD]

private lemma metric_deriv (hc : CurrentRegular f) (x : Space) (v w : Vec) :
    HasFDerivAt (fun y => pairing (f.g y) v w)
      (∑ i, ∑ j, w j • (v i • fderiv ℝ (fun y => f.g y i j) x)) x :=
  HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
    ((((hc.metric i j).differentiable (by simp) x).hasFDerivAt).mul_const (v i)).mul_const (w j)

private lemma pair_sum (hc : CurrentRegular f) (x : Space) (v w d : Vec) :
    fderiv ℝ (fun y => pairing (f.g y) v w) x (spacePart d) =
      ∑ b, ∑ i, ∑ j, d b * v i * w j * partialD b (fun y => f.g y i j) x := by
  rw [dir_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [partialD,(metric_deriv hc x v w).fderiv,sum_apply,
    smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma lower_conn (hc : CurrentRegular f) (x : Space) (i b c : Index) :
    ∑ a, f.g x i a * f.Γ a b c x =
      (partialD b (fun y => f.g y i c) x + partialD c (fun y => f.g y i b) x -
        partialD i (fun y => f.g y b c) x) / 2 := by
  let v : Vec := fun l => partialD b (fun y => f.g y l c) x +
    partialD c (fun y => f.g y l b) x - partialD l (fun y => f.g y b c) x
  have hh : f.g x *ᵥ f.gi x *ᵥ v = v := by rw [mulVec_mulVec,hc.inverse,one_mulVec]
  simp only [Dust.Fields.Γ,← mul_div_assoc,← Finset.sum_div]
  exact congrArg (fun z : ℝ => z / 2) (congrFun hh i)

private lemma component_acc (hc : CurrentRegular f) (x : Space) (a : Index) :
    f.acceleration a x = fderiv ℝ f.u x (spacePart (f.u x)) a +
      ∑ b, ∑ c, f.u x b * f.u x c * f.Γ a b c x := by
  have hh : HasFDerivAt f.u (ContinuousLinearMap.pi fun i =>
      fderiv ℝ (fun y => f.u y i) x) x := hasFDerivAt_pi.mpr fun i =>
    ((hc.velocity i).differentiable (by simp) x).hasFDerivAt
  rw [hh.fderiv,ContinuousLinearMap.pi_apply,dir_sum]
  simp only [Dust.Fields.acceleration,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private lemma acc_component_pair (hc : CurrentRegular f) (x : Space) (i : Index) :
    (∑ a, f.g x i a * (∑ b, ∑ c, f.u x b * f.u x c * f.Γ a b c x)) =
      ∑ b, ∑ c, f.u x b * f.u x c * ((partialD b (fun y => f.g y i c) x +
        partialD c (fun y => f.g y i b) x - partialD i (fun y => f.g y b c) x) / 2) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← lower_conn hc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma acc_component_merge (hc : CurrentRegular f) (x : Space) (i : Index) (s : ℝ) :
    (∑ a, f.g x i a * s * (∑ b, ∑ c, f.u x b * f.u x c * f.Γ a b c x)) =
      (∑ b, ∑ c, f.u x b * s * f.u x c * partialD b (fun y => f.g y i c) x) -
      (∑ b, ∑ c, s * f.u x b * f.u x c * partialD i (fun y => f.g y b c) x) / 2 := by
  simp only [mul_comm (f.g x i _) s, mul_assoc s (f.g x i _),← Finset.mul_sum]
  rw [acc_component_pair hc]
  have he : (∑ b, ∑ c, f.u x b * s * f.u x c * partialD b (fun y => f.g y i c) x) =
      ∑ b, ∑ c, ((f.u x b * s * f.u x c * partialD b (fun y => f.g y i c) x)/2 +
      (f.u x c * s * f.u x b * partialD c (fun y => f.g y i b) x)/2) := by
    simp only [Finset.sum_add_distrib,← Finset.sum_div]
    rw [Finset.sum_comm (f:=fun b c => f.u x c * s * f.u x b *
      partialD c (fun y => f.g y i b) x)]
    ring
  rw [he]
  simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem accel_pair (hc : CurrentRegular f) (x : Space) (w : Vec) :
    pairing (f.g x) w (fun i => f.acceleration i x) =
      pairing (f.g x) w (fderiv ℝ f.u x (spacePart (f.u x))) +
      fderiv ℝ (fun y => pairing (f.g y) w (f.u x)) x (spacePart (f.u x)) -
      fderiv ℝ (fun y => pairing (f.g y) (f.u x) (f.u x)) x (spacePart w)/2 := by
  rw [pair_sum hc,pair_sum hc,Finset.sum_comm (f:=fun b i =>
      ∑ j, f.u x b * w i * f.u x j * partialD b (fun y => f.g y i j) x)]
  simp only [pairing,component_acc hc,mul_add,Finset.sum_add_distrib]
  rw [add_sub_assoc]
  congr 1
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => acc_component_merge hc x i (w i)

private def spinMap (θ : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := spin θ
    map_add' := by
      intro v w
      ext i
      fin_cases i <;> simp [spin,rotation,xy] <;> ring
    map_smul' := by
      intro c v
      ext i
      fin_cases i <;> simp [spin,rotation,xy] <;> ring }

private def spinVec (θ : ℝ) : Vec →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap {
    toFun := liftSpin θ
    map_add' := by
      intro v w
      ext i
      fin_cases i <;> simp [liftSpin,spacePart,spin,rotation,xy] <;> ring
    map_smul' := by
      intro c v
      ext i
      fin_cases i <;> simp [liftSpin,spacePart,spin,rotation,xy] <;> ring }

private lemma spin_unwind (θ : ℝ) (v : Vec) : liftSpin θ (liftSpin (-θ) v) = v := by
  ext i
  fin_cases i <;> simp [liftSpin,spacePart,spin,rotation,xy]
  · linear_combination v 1 * sin_sq_add_cos_sq θ
  · linear_combination v 2 * sin_sq_add_cos_sq θ

private lemma metric_spin_deriv (hc : CurrentRegular f) (hs : AxialFields f)
    (θ : ℝ) (x : Space) (v w d : Vec) :
    fderiv ℝ (fun y => pairing (f.g y) (liftSpin θ v) (liftSpin θ w))
      (spin θ x) (spacePart (liftSpin θ d)) =
    fderiv ℝ (fun y => pairing (f.g y) v w) x (spacePart d) := by
  let g : Space → ℝ := fun y => pairing (f.g y) (liftSpin θ v) (liftSpin θ w)
  have he : g ∘ spinMap θ = (fun y => pairing (f.g y) v w) :=
    funext fun y => hs.metric θ y v w
  have hd : DifferentiableAt ℝ g (spinMap θ x) :=
    (metric_deriv hc _ _ _).differentiableAt
  rw [← he,fderiv_comp x hd (spinMap θ).differentiableAt,(spinMap θ).hasFDerivAt.fderiv]
  rfl

private lemma flow_spin_deriv (hc : CurrentRegular f) (hs : AxialFields f)
    (θ : ℝ) {x : Space} (hx : ∀ᶠ y in 𝓝 x, y ∈ f.support) (d : Vec) :
    fderiv ℝ f.u (spin θ x) (spacePart (liftSpin θ d)) =
      liftSpin θ (fderiv ℝ f.u x (spacePart d)) := by
  have hd (y : Space) : DifferentiableAt ℝ f.u y := differentiableAt_pi.mpr fun i =>
    (hc.velocity i).differentiable (by simp) y
  have he : f.u ∘ spinMap θ =ᶠ[𝓝 x] spinVec θ ∘ f.u := by
    filter_upwards [hx] with y hy
    exact hs.flow θ y hy
  have hf := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (hd _) (spinMap θ).differentiableAt,
    fderiv_comp x (spinVec θ).differentiableAt (hd x),
    (spinMap θ).hasFDerivAt.fderiv,(spinVec θ).hasFDerivAt.fderiv] at hf
  exact DFunLike.congr_fun hf (spacePart d)

private lemma pairing_sep (hc : CurrentRegular f) (x : Space) {v w : Vec}
    (h : ∀ z, pairing (f.g x) z v = pairing (f.g x) z w) : v = w := by
  have he : f.g x *ᵥ v = f.g x *ᵥ w := by
    ext i
    simpa [pairing,basis,Pi.single_apply,Matrix.mulVec,dotProduct] using h (basis i)
  have hi := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Index)).mp (hc.inverse x)
  rw [← one_mulVec v,← one_mulVec w,← hi,← mulVec_mulVec,← mulVec_mulVec,he]

theorem accel_spin (hc : CurrentRegular f) (hs : AxialFields f) (θ : ℝ) {x : Space}
    (hx : ∀ᶠ y in 𝓝 x, y ∈ f.support) :
    (fun i => f.acceleration i (spin θ x)) = liftSpin θ (fun i => f.acceleration i x) := by
  apply pairing_sep hc (spin θ x)
  intro z
  obtain ⟨w,rfl⟩ : ∃ w, liftSpin θ w = z := ⟨_,spin_unwind θ z⟩
  rw [hs.metric,accel_pair hc,accel_pair hc,hs.flow θ x hx.self_of_nhds,
    flow_spin_deriv hc hs θ hx,hs.metric,metric_spin_deriv hc hs,metric_spin_deriv hc hs]
end Dust.Spectral
