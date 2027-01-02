import Ring.NewtonSmooth

noncomputable section
open Dust.Finite Dust.Clock Real Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000

private def ramp (t : ℝ) := t * smoothTransition t
private lemma ramp_smooth : ContDiff ℝ ∞ ramp := contDiff_id.mul smoothTransition.contDiff

private lemma ramp_bound : ∃ C : ℝ, 0 < C ∧ ∀ t, ‖deriv ramp t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (ramp_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1,by positivity,fun t => ?_⟩
  rcases lt_or_ge t 0 with h|h
  · have he : ramp =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with x hx
      simp [ramp,smoothTransition.zero_of_nonpos hx.le]
    rw [he.deriv_eq]
    simp
  rcases le_or_gt t 1 with ht|ht
  · exact (hC _ ⟨h,ht⟩).trans (le_max_left _ _)
  have he : ramp =ᶠ[𝓝 t] id := by
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [ramp,smoothTransition.one_of_one_le hx.le]
  rw [he.deriv_eq]
  simp

private def excess (x : XY) := x.1^2+x.2^2-4
private lemma excess_smooth : ContDiff ℝ ∞ excess := by unfold excess; fun_prop
private def multiplier (d t : ℝ) := 1 - d * ramp (t/d) / 6
private lemma mult_smooth (d : ℝ) : ContDiff ℝ ∞ (multiplier d) := by
  unfold multiplier
  have h := ramp_smooth
  fun_prop

private lemma mult_deriv {d : ℝ} (hd : 0 < d) (t : ℝ) :
    HasDerivAt (multiplier d) (-deriv ramp (t/d) / 6) t := by
  have hh := (ramp_smooth.differentiable (by simp) (t/d)).hasDerivAt
  apply (((hh.comp t ((hasDerivAt_id' t).div_const d)).const_mul d).div_const 6).const_sub 1
    |>.congr_deriv
  field_simp

private def foldDisk (d : ℝ) (x : XY) := multiplier d (excess x) • x
private lemma fold_smooth (d : ℝ) : ContDiff ℝ ∞ (foldDisk d) :=
  ((mult_smooth d).comp excess_smooth).smul contDiff_id

private lemma mult_eq {d t : ℝ} (hd : 0 < d) (ht : t ≤ 0) : multiplier d t = 1 := by
  simp [multiplier,ramp,smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hd.le)]

private lemma mult_bound {d t : ℝ} (hd : 0 < d) (ht : t ≤ 5) :
    0 ≤ multiplier d t ∧ multiplier d t ≤ 1 := by
  rcases le_or_gt t 0 with h|h
  · rw [mult_eq hd h]; simp
  have hh : d * ramp (t/d) = t * smoothTransition (t/d) := by unfold ramp; field_simp
  rw [multiplier,hh]
  constructor
  · linarith [mul_le_of_le_one_right h.le (smoothTransition.le_one (t/d))]
  · linarith [mul_nonneg h.le (smoothTransition.nonneg (t/d))]

private lemma fold_image {d : ℝ} (hd : 0 < d) {x : XY} (hx : x ∈ closedRegion 3) :
    excess (foldDisk d x) ≤ d := by
  change x.1^2+x.2^2 ≤ 3^2 at hx
  have ht : excess x ≤ 5 := by unfold excess; linarith
  have he : excess (foldDisk d x) =
      multiplier d (excess x)^2 * (excess x + 4) - 4 := by
    simp only [foldDisk,excess,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  rcases le_or_gt (excess x) d with h|h
  · have hb := mult_bound hd ht
    have hp : 0 ≤ excess x + 4 := by unfold excess; linarith [sq_nonneg x.1,sq_nonneg x.2]
    have hq : multiplier d (excess x)^2 ≤ 1 := by nlinarith [hb.1,hb.2]
    linarith [mul_le_of_le_one_left hp hq]
  have hm : multiplier d (excess x) = 1 - excess x/6 := by
    rw [multiplier,ramp,smoothTransition.one_of_one_le ((one_le_div hd).mpr h.le)]
    field_simp
  rw [hm]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (excess x))]

private lemma fold_bound : ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → ∀ x ∈ closedRegion 3,
    ‖fderiv ℝ (foldDisk d) x‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := ramp_bound
  obtain ⟨B,hb⟩ := (compact_closedRegion 3).exists_bound_of_continuousOn
    (excess_smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨1 + (A/6 * |B|) * 3,by positivity,?_⟩
  intro d hd x hx
  have h := (mult_deriv hd (excess x)).comp_hasFDerivAt x
    (excess_smooth.differentiable (by simp) x).hasFDerivAt
  have he := (h.fun_smul (hasFDerivAt_id x)).fderiv
  have ht : excess x ≤ 5 := by
    change x.1^2+x.2^2 ≤ 3^2 at hx
    unfold excess; linarith
  have hn : ‖x‖ ≤ 3 := by
    change x.1^2+x.2^2 ≤ 3^2 at hx
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    constructor <;> nlinarith [sq_abs x.1,sq_abs x.2,sq_nonneg x.1,sq_nonneg x.2]
  unfold foldDisk
  erw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,ContinuousLinearMap.norm_id,mul_one,Function.comp_apply,Real.norm_eq_abs,
    abs_of_nonneg (mult_bound hd ht).1,ContinuousLinearMap.norm_smulRight_apply,norm_smul,
    norm_div,norm_neg,Real.norm_ofNat]
  exact add_le_add (mult_bound hd ht).2 (mul_le_mul
    (mul_le_mul (div_le_div_of_nonneg_right (ha _) (by norm_num))
      ((hb x hx).trans (le_abs_self B)) (norm_nonneg _) (by positivity)) hn
        (norm_nonneg _) (by positivity))

private lemma collar_control {U : XY → XY} (hU : ContDiff ℝ ∞ U)
    {b : ℝ} (hb : ∀ x ∈ closedRegion 2, ‖U x‖ < b ∧ ‖fderiv ℝ U x‖ < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, excess x ≤ d → ‖U x‖ ≤ b ∧ ‖fderiv ℝ U x‖ ≤ b := by
  let S := {x | ‖U x‖ < b ∧ ‖fderiv ℝ U x‖ < b}
  have hs : IsOpen S := (isOpen_lt hU.continuous.norm continuous_const).inter
    (isOpen_lt (hU.continuous_fderiv (by simp)).norm continuous_const)
  have hk := (compact_closedRegion 3).inter_right hs.isClosed_compl
  suffices ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ x ∈ closedRegion 3 ∩ Sᶜ, d < excess x by
    obtain ⟨d,hd,hd1,hh⟩ := this
    refine ⟨d,hd,fun x hx => ?_⟩
    have hx3 : x ∈ closedRegion 3 := by
      change x.1^2+x.2^2 ≤ 3^2
      unfold excess at hx; linarith
    have hm : x ∈ S := by by_contra h; exact (hh x ⟨hx3,h⟩).not_ge hx
    exact ⟨hm.1.le,hm.2.le⟩
  by_cases he : (closedRegion 3 ∩ Sᶜ).Nonempty
  · obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn he excess_smooth.continuous.continuousOn
    have hx0 : 0 < excess x := by
      by_contra! h
      apply hx.2
      apply hb
      change x.1^2+x.2^2 ≤ 2^2
      unfold excess at h; linarith
    exact ⟨min 1 (excess x/2),by positivity,min_le_left _ _,fun _ hy =>
      (min_le_right _ _).trans_lt ((half_lt_self hx0).trans_le (hmin hy))⟩
  exact ⟨1,one_pos,le_rfl,fun x hx => (he ⟨x,hx⟩).elim⟩

/-- A smooth extension need only be small on the disk. Fold the cutoff
annulus back into a sufficiently thin neighborhood of the disk, with a
derivative bound independent of its thickness. -/
theorem smooth_trim {a : ℝ} (ba : 1 < a-1) {δ : ℝ} (hδ : 0 < δ) :
    let h : 1 < a := by linarith
    ∃ η : ℝ, 0 < η ∧ ∀ V : DiskVector h, ‖V‖ < η →
      ∀ U : XY → XY, ContDiff ℝ ∞ U → EqOn U (vectorValue h V) (closedRegion 2) →
      ∃ W : XY → XY, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
        EqOn W U (closedRegion 2) ∧ (∀ x, 3 < rad x → W x = 0) ∧
        ∀ x, ‖W x‖ ≤ δ ∧ ‖fderiv ℝ W x‖ ≤ δ := by
  intro h
  obtain ⟨C,hC,hc⟩ := fold_bound
  obtain ⟨B,hb⟩ := (compact_closedRegion 3).exists_bound_of_continuousOn
    (diskCutoff_smooth.continuous_fderiv (by simp)).continuousOn
  let b := δ / (1+C+|B|)
  have hb0 : 0 < b := by unfold b; positivity
  have hbδ : b * (1+C+|B|) = δ := div_mul_cancel₀ _ (by positivity)
  have hb1 : b ≤ δ := by nlinarith [mul_pos hb0 hC,mul_nonneg hb0.le (abs_nonneg B)]
  obtain ⟨η,hη,hh⟩ := shape_bounds ba (b/2) (by positivity)
  refine ⟨η,hη,?_⟩
  intro V hV U hU he
  have hv := lift_shape ba (V,0)
  have hv' := shape_c1 hv
  have hsmall := hh hv hv' hV
  have hdisk (x : XY) (hx : x ∈ closedRegion 2) : fderiv ℝ U x = fderiv ℝ (vectorValue h V) x := by
    apply ContinuousLinearMap.ext
    intro y
    apply closed_disk_eq ((hU.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=y)))
      ((hv'.continuous_fderiv one_ne_zero).clm_apply continuous_const) _ hx
    intro p hp
    have ht : U =ᶠ[𝓝 p] vectorValue h V := by
      filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hp)] with z hz
      exact he ((arc_disk (by norm_num)).mpr hz.le)
    rw [ht.fderiv_eq]
  obtain ⟨d,hd,hb'⟩ := collar_control hU (b:=b) (by
    intro x hx
    rw [he hx,hdisk x hx]
    exact ⟨(hsmall x).1.trans_lt (half_lt_self hb0),(hsmall x).2.trans_lt (half_lt_self hb0)⟩)
  let W := fun x => diskCutoff x • U (foldDisk d x)
  have hz (x : XY) (hx : 3 < rad x) : W x = 0 := by
    unfold W
    rw [diskCutoff_zero (by nlinarith [arc_sq x] : 9 ≤ x.1^2+x.2^2),zero_smul]
  refine ⟨W,diskCutoff_smooth.smul (hU.comp (fold_smooth d)),arc_compact hz,?_,hz,?_⟩
  · intro x hx
    change x.1^2+x.2^2 ≤ 2^2 at hx
    simp [W,foldDisk,diskCutoff_one (by linarith : x.1^2+x.2^2 ≤ 4),
      mult_eq hd (show excess x ≤ 0 by unfold excess; linarith)]
  intro x
  by_cases hx : x ∈ closedRegion 3
  · have ht := hb' _ (fold_image hd hx)
    have hm : ‖diskCutoff x‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (diskCutoff_bounds x).1]
      exact (diskCutoff_bounds x).2
    constructor
    · rw [show W x = diskCutoff x • U (foldDisk d x) from rfl,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (ht.1.trans hb1)
    have h1 := hU.differentiable (by simp) (foldDisk d x)
    have h2 := (fold_smooth d).differentiable (by simp) x
    change ‖fderiv ℝ (fun p => diskCutoff p • (U ∘ foldDisk d) p) x‖ ≤ δ
    rw [fderiv_fun_smul (diskCutoff_smooth.differentiable (by simp) x) (h1.comp x h2),
      fderiv_comp x h1 h2]
    apply (norm_add_le _ _).trans
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    apply (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hm).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ht.2 (hc d hd x hx) (norm_nonneg _) hb0.le)))
      (mul_le_mul ((hb x hx).trans (le_abs_self B)) ht.1 (norm_nonneg _) (abs_nonneg _))).trans
    nlinarith
  · rw [arc_disk (by norm_num),not_le] at hx
    have hw : W =ᶠ[𝓝 x] fun _ => 0 :=
      (rad_cont.continuousAt.eventually (lt_mem_nhds hx)).mono hz
    rw [hw.self_of_nhds,hw.fderiv_eq]
    simp [hδ.le]

end Dust.Spectral
