import Ring.SpatialDisplace

noncomputable section
open Filter Topology Asymptotics
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {s : ℝ}

private def readAt (h : 3/2 < s) (p : Space) : Coeff →L[ℝ] ℝ :=
  Complex.reCLM.comp ((BoundedContinuousFunction.evalCLM ℝ (WithLp.toLp 2 p)).comp (sobolevEmbed h))

private lemma readAt_cont (h : 3/2 < s) (ha : 3/2 < s-1) : Continuous (readAt h) := by
  apply LipschitzWith.continuous (K := ⟨chartCost ha,chartCost_nonneg ha⟩)
  apply LipschitzWith.of_dist_le_mul
  intro y x
  rw [dist_eq_norm,dist_eq_norm]
  change _ ≤ chartCost ha * ‖y - x‖
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (chartCost_nonneg ha) (norm_nonneg _))
  intro a
  rw [mul_right_comm]
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (f := scalar h a)
    (fun z _ => (scalar_c1 ha a).differentiable one_ne_zero z) _ convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  intro z _
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (chartCost_nonneg ha) (norm_nonneg _)) (scalar_bound ha a z)

private lemma small_dual {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (A : F → G) (hc : Continuous A) (x : F) {c : ℝ} (hc' : 0 < c) :
    ∃ r > 0, ∀ z ∈ Metric.ball x r, ‖A z - A x‖ < c := by
  obtain ⟨r,hr,hb⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) c hc'
  exact ⟨r,hr,fun z hz => by rw [← dist_eq_norm]; exact hb hz⟩

/-- Uniform control of the scalar remainder over the unit ball of coefficients. -/
private lemma dual_c1 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : F → E →L[ℝ] ℝ)
    (A : F → E →L[ℝ] F →L[ℝ] ℝ) (hc : Continuous A)
    (hd : ∀ (x : F) (a : E), HasFDerivAt (fun y => T y a) (A x a) x) :
    ContDiff ℝ 1 T := by
  have ht (x : F) : HasFDerivAt T (A x).flip x := by
    rw [hasFDerivAt_iff_isLittleO]
    apply IsLittleO.of_bound
    intro c hc'
    obtain ⟨r,hr,hb⟩ := small_dual A hc x hc'
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc'.le (norm_nonneg _))
    intro a
    rw [mul_right_comm]
    apply Convex.norm_image_sub_le_of_norm_fderiv_le' (f := fun p => T p a) (φ := A x a)
      (fun z _ => (hd z a).differentiableAt) _ (convex_ball x r) (Metric.mem_ball_self hr) hy
    intro z hz
    rw [(hd z a).fderiv]
    have hzx : ‖A z - A x‖ < c := hb z hz
    exact ((A z - A x).le_opNorm a).trans (mul_le_mul_of_nonneg_right hzx.le (norm_nonneg _))
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (ht x).differentiableAt,?_⟩
  rw [show fderiv ℝ T = fun x => (A x).flip from funext fun x => (ht x).fderiv]
  exact (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).continuous.comp hc

private def gradOp (ha : 3/2 < s-1) (p : Space) : Coeff →L[ℝ] Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, ((readAt ha p).comp (diff s i)).smulRight
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)

private lemma grad_eq (h : 3/2 < s) (ha : 3/2 < s-1) (p : Space) (a : Coeff) :
    HasFDerivAt (scalar h a) (gradOp ha p a) p := by
  have he : fderiv ℝ (scalar h a) p = gradOp ha p a := by
    ext w
    rw [direction_spatial]
    simp only [gradOp,Fin.sum_univ_three,add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,scalar_partial ha]
    change _ = scalar ha (diff s 0 a) p * w 0 + scalar ha (diff s 1 a) p * w 1 +
      scalar ha (diff s 2 a) p * w 2
    ring
  rw [← he]
  exact ((scalar_c1 ha a).differentiable one_ne_zero p).hasFDerivAt

private lemma add_three {G : Type} [NormedAddCommGroup G] {f g h : Space → G}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => f x + g x + h x) := (hf.add hg).add hh

private lemma readAt_c1 (h : 3/2 < s) (ha : 3/2 < s-2) :
    ContDiff ℝ 1 (readAt h) := by
  let h1 : 3/2 < s-1 := by linarith
  refine dual_c1 _ (gradOp h1) ?_ (grad_eq h h1)
  have ht := readAt_cont h1 (by linarith)
  have hc (i : Fin 3) : Continuous (fun x => ((readAt h1 x).comp (diff s i)).smulRight
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)) :=
    (continuous_const (y := ContinuousLinearMap.toSpanSingleton ℝ
       (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ))).clm_comp
        (ht.clm_comp (continuous_const (y := diff s i)))
  unfold gradOp
  simp only [Fin.sum_univ_three]
  exact add_three (G := Coeff →L[ℝ] Space →L[ℝ] ℝ) (hc 0) (hc 1) (hc 2)

private lemma joint_succ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : F → E →L[ℝ] ℝ) (hT : Continuous T)
    (D : E × F → F →L[ℝ] ℝ) {m : ℕ} (hc : ContDiff ℝ m T) (hD : ContDiff ℝ m D)
    (hd : ∀ (x : E) (y : F), HasFDerivAt (fun z => T z x) (D (x,y)) y) :
    ContDiff ℝ ((m : WithTop ℕ∞) + 1) (fun p : E × F => T p.2 p.1) := by
  let L := fun p : E × F => (T p.2).comp (ContinuousLinearMap.fst ℝ E F) +
    (D p).comp (ContinuousLinearMap.snd ℝ E F)
  have hL : ContDiff ℝ m L :=
    ((hc.comp contDiff_snd).clm_comp contDiff_const).add (hD.clm_comp contDiff_const)
  have hf (p : E × F) : HasFDerivAt (fun q : E × F => T q.2 q.1) (L p) p := by
    have hmix : (fun q : E × F => (T q.2 - T p.2) (q.1 - p.1)) =o[𝓝 p] fun q => q - p := by
      apply IsLittleO.of_bound
      intro c hc
      have ht : Continuous (fun q : E × F => ‖T q.2 - T p.2‖) :=
        ((hT.comp continuous_snd).sub continuous_const).norm
      filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
        (show ‖T p.2 - T p.2‖ < c by simpa using hc))] with q hq
      exact ((T q.2 - T p.2).le_opNorm _).trans
        (mul_le_mul (le_of_lt hq) (norm_fst_le (q-p)) (norm_nonneg _) hc.le)
    have hr := hasFDerivAt_iff_isLittleO.mp ((hd p.1 p.2).comp p hasFDerivAt_snd)
    rw [hasFDerivAt_iff_isLittleO]
    convert hmix.add hr using 1
    funext q
    simp [L,map_sub]
    abel
  exact contDiff_succ_iff_fderiv.mpr ⟨fun p => (hf p).differentiableAt,by simp,
    by rw [show fderiv ℝ (fun p : E × F => T p.2 p.1) = L from funext fun p => (hf p).fderiv]; exact hL⟩

private def jointGrad (ha : 3/2 < s-1) (p : Coeff × Space) :=
  ∑ i : Fin 3, scalar ha (diff s i p.1) p.2 • (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)

private lemma jointGrad_spec (h : 3/2 < s) (ha : 3/2 < s-1) (a : Coeff) (x : Space) :
    HasFDerivAt (fun y => readAt h y a) (jointGrad ha (a,x)) x := by
  have he : jointGrad ha (a,x) = gradOp ha x a := by
    simp only [jointGrad,gradOp,Fin.sum_univ_three,add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [he]
  exact grad_eq h ha x a

theorem scalar_joint_c1 (hs : 3/2 < s) (ha : 3/2 < s-1) :
    ContDiff ℝ 1 (fun p : Coeff × Space => scalar hs p.1 p.2) := by
  have ht := readAt_cont hs ha
  have hg : Continuous (jointGrad ha) := by
    unfold jointGrad
    apply continuous_finsetSum
    intro i _
    let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
    have hr : Continuous (fun p : Coeff × Space => scalar ha (diff s i p.1) p.2) :=
      Complex.continuous_re.comp (((sobolevEmbed ha).continuous.comp
      ((diff s i).continuous.comp continuous_fst)).eval (T.continuous.comp continuous_snd))
    exact hr.smul continuous_const
  have he := joint_succ (m := 0) _ ht (jointGrad ha) (contDiff_zero.mpr ht)
    (contDiff_zero.mpr hg) (jointGrad_spec hs ha)
  simp only [Nat.cast_zero,zero_add] at he
  exact he

theorem scalar_joint_c2 (hs : 3/2 < s) (ha : 3/2 < s-2) :
    ContDiff ℝ 2 (fun p : Coeff × Space => scalar hs p.1 p.2) := by
  let h1 : 3/2 < s-1 := by linarith
  have ht := readAt_c1 hs ha
  have hg : ContDiff ℝ 1 (jointGrad h1) := by
    unfold jointGrad
    apply ContDiff.sum
    intro i _
    exact ((scalar_joint_c1 h1 (by linarith)).comp
      (((diff s i).contDiff.comp contDiff_fst).prodMk contDiff_snd)).smul contDiff_const
  have he := joint_succ (m := 1) _ ht.continuous (jointGrad h1)
    (by simpa using ht) (by simpa using hg) (jointGrad_spec hs h1)
  norm_num at he
  exact he

end Dust.Spectral.Spatial
