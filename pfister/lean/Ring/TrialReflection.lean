import Ring.TrialMatter

noncomputable section
open Dust.Finite Dust.Clock
namespace Dust.RelMotion
set_option maxHeartbeats 1000000

/-- The negative of the spacetime reflection, to keep the velocity future directed. -/
def futureSign : Vec := ![1,-1,1,1]
def reflectMetric (H : Tensor) : Tensor := fun i j => futureSign i * futureSign j * H i j
def reflectFlow (V : XY) : XY := (-V.1,V.2)
def reflectFuture (u : Vec) : Vec := fun i => futureSign i * u i

lemma future_sq (i : Index) : futureSign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [futureSign]

lemma reflect_det (H : Tensor) : (reflectMetric H).det = H.det := by
  let D : Tensor := Matrix.diagonal futureSign
  have hd : D * D = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D,← sq,future_sq]
    simp [D,h]
  have he : reflectMetric H = D * H * D := by
    ext i j
    simp [D,reflectMetric]
    ring
  rw [he,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hd,
    Matrix.det_one,one_mul]

lemma reflect_perturbed (δ : ℝ) (H : Tensor) :
    perturbed δ (reflectMetric H) = reflectMetric (perturbed δ H) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [perturbed,reflectMetric,← sq,future_sq]
  simp [perturbed,reflectMetric,flat_eq,Dust.flat,h]
  ring

lemma reflect_lower (g : Tensor) (u : Vec) (i : Index) :
    lower (reflectMetric g) (reflectFuture u) i = futureSign i * lower g u i := by
  unfold lower
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change futureSign i * futureSign j * g i j * (futureSign j * u j) = _
  linear_combination futureSign i * g i j * u j * future_sq j

lemma reflect_pairing (g : Tensor) (u v : Vec) :
    pairing (reflectMetric g) (reflectFuture u) (reflectFuture v) = pairing g u v := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change futureSign i * futureSign j * g i j * (futureSign i * u i) * (futureSign j * v j) = _
  linear_combination futureSign j ^ 2 * g i j * u i * v j * future_sq i +
    g i j * u i * v j * future_sq j

lemma reflect_velocity (δ R b : ℝ) (V : XY) :
    velocity δ R b (reflectFlow V) = reflectFuture (velocity δ R b V) := by
  funext i
  fin_cases i <;> simp [velocity,reflectFlow,reflectFuture,futureSign]

lemma reflect_phi (R : ℝ) : reflectFuture (phiVec R) = phiVec R := by
  funext i
  fin_cases i <;> simp [phiVec,reflectFuture,futureSign]

theorem reflect_clock (δ R L : ℝ) (V : XY) (H : Tensor) :
    gammaAt δ R L (reflectFlow V) (reflectMetric H) = gammaAt δ R L V H ∧
    rateAt δ R L (reflectFlow V) (reflectMetric H) = rateAt δ R L V H := by
  have ha : coeffA δ (reflectFlow V) (reflectMetric H) = coeffA δ V H := by
    unfold coeffA meridian
    rw [reflect_perturbed,reflect_velocity,reflect_pairing]
  have hc : coeffC δ R (reflectMetric H) = coeffC δ R H := by
    unfold coeffC
    rw [reflect_perturbed]
    simpa only [reflect_phi] using reflect_pairing (perturbed δ H) (phiVec R) (phiVec R)
  have hd : coeffD δ R (reflectFlow V) (reflectMetric H) = coeffD δ R V H := by
    unfold coeffD meridian
    rw [reflect_velocity]
    simpa only [reflect_phi] using congrArg (δ * ·) (reflect_pairing H (velocity δ 0 0 V) (phiVec R))
  simp only [gammaAt,rateAt,ha,hc,hd,and_self]

theorem reflect_fourVelocity (δ R L : ℝ) (V : XY) (H : Tensor) :
    fourVelocity δ R L (reflectFlow V) (reflectMetric H) =
      reflectFuture (fourVelocity δ R L V H) := by
  obtain ⟨hg,hr⟩ := reflect_clock δ R L V H
  unfold fourVelocity
  rw [hg,hr,reflect_velocity]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,reflectFuture]
  ring

theorem reflect_scaledMatter (δ R L ε J w : ℝ) (V : XY) (H : Tensor) (i j : Index) :
    scaledMatter δ R L ε J w (reflectFlow V) (reflectMetric H) i j =
      futureSign i * futureSign j * scaledMatter δ R L ε J w V H i j := by
  unfold scaledMatter scaledDensity massFactor matterRhs
  rw [reflect_perturbed,reflect_det,(reflect_clock δ R L V H).1,reflect_fourVelocity,
    reflect_lower,reflect_lower]
  unfold reflectMetric
  ring

def labelMirror : XY →L[ℝ] XY :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma reflect_jac {X : XY → XY} (hx : Differentiable ℝ X)
    (hs : ∀ a, X (labelMirror a) = labelMirror (X a)) (a : XY) :
    (fderiv ℝ X (labelMirror a)).det = (fderiv ℝ X a).det := by
  have h := (hx (labelMirror a)).hasFDerivAt.comp a labelMirror.hasFDerivAt
  have h' := labelMirror.hasFDerivAt.comp a (hx a).hasFDerivAt
  rw [show X ∘ labelMirror = labelMirror ∘ X from funext hs] at h
  have he (v : XY) := DFunLike.congr_fun (h.unique h') v
  have h1 := he (1,0)
  have h2 := he (0,1)
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [show labelMirror (1,0) = (1,0) by simp [labelMirror]] at h1
  rw [show labelMirror (0,1) = -((0,1):XY) by simp [labelMirror],map_neg,neg_eq_iff_eq_neg] at h2
  rw [det_xy,det_xy,h1,h2]
  simp [labelMirror]

/-- The compact matter source transforms as a two-index tensor under the
combined time, azimuth and height reversal, even before free fall is imposed. -/
theorem trial_reflection {E : Type} (z : E) (δ ε L : ℝ)
    {X V : E × XY → XY} {H : E × XY → Tensor}
    (hx : Differentiable ℝ (fun a => X (z,a)))
    (hs : ∀ a, X (z,labelMirror a) = labelMirror (X (z,a)))
    (hv : ∀ a, V (z,labelMirror a) = reflectFlow (V (z,a)))
    (hh : ∀ a, H (z,labelMirror a) = reflectMetric (H (z,a)))
    (a : XY) (i j : Index) :
    let M := fun q => scaledMatter δ (trialRadius ε X (z,q)) L ε (trialJac X (z,q))
      (density q) (V (z,q)) (H (z,q)) i j
    M (labelMirror a) = futureSign i * futureSign j * M a := by
  have hr : trialRadius ε X (z,labelMirror a) = trialRadius ε X (z,a) := by
    simp only [trialRadius,hs]
    rfl
  have hj : trialJac X (z,labelMirror a) = trialJac X (z,a) := reflect_jac hx hs a
  have hd : density (labelMirror a) = density a := by simp [density,rad,labelMirror]
  dsimp only
  rw [hr,hj,hd,hv,hh,reflect_scaledMatter]

end Dust.RelMotion
