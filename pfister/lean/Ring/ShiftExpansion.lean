import Ring.ShiftDirection

noncomputable section
namespace Dust.Spectral.Spatial
variable {r : ℝ}

def wSpatial (w : Space) : Dust.Vec := Fin.cons 0 w

@[simp] theorem wSpatial_zero (w : Space) : wSpatial w 0 = 0 := rfl
@[simp] theorem wSpatial_succ (w : Space) (k : Fin 3) : wSpatial w k.succ = w k := by
  simp [wSpatial]

def shiftB (χ : ShiftCut r) (w : Space) (i l : Index) (x : Space) : ℝ :=
  basis i l - (partialD i χ.val x / (1 + fderiv ℝ χ.val x w)) * wSpatial w l

theorem shift_partial_expand (χ : ShiftCut r) (w : Space) (i : Index)
    (f : Space → ℝ) (x : Space) :
    shiftPartial χ w i f x = ∑ l, shiftB χ w i l x * partialD l f x := by
  have he : shiftDir χ w x (spacePart (basis i)) =
      ∑ l, shiftB χ w i l x • spacePart (basis l) := by
    ext k
    simp [Finset.sum_apply,spacePart,basis,Pi.single_apply,shiftDir,shiftB,partialD]
  rw [shiftPartial,he,map_sum]
  simp only [map_smul,smul_eq_mul,partialD]

private theorem dCut (χ : ShiftCut r) (v : Space) :
    ContDiff ℝ 1 (fun x => fderiv ℝ χ.val x v) :=
  ((χ.hd.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)

theorem shiftB_diff (χ : ShiftCut r) (w : Space)
    (hn : ∀ x, 1 + fderiv ℝ χ.val x w ≠ 0) (i l : Index) :
    Differentiable ℝ (shiftB χ w i l) :=
  (show ContDiff ℝ 1 (shiftB χ w i l) from
    contDiff_const.sub (((dCut χ (spacePart (basis i))).div
      (contDiff_const.add (dCut χ w)) hn).mul contDiff_const)).differentiable one_ne_zero

theorem shift_second_expand (χ : ShiftCut r) (w : Space)
    (hn : ∀ x, 1 + fderiv ℝ χ.val x w ≠ 0) {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Index) (x : Space) :
    shiftPartial χ w i (shiftPartial χ w j f) x =
      ∑ k, shiftB χ w i k x * ∑ l, (partialD k (shiftB χ w j l) x * partialD l f x +
        shiftB χ w j l x * partialD k (partialD l f) x) := by
  have hd (l : Index) : DifferentiableAt ℝ (partialD l f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  have hB (l : Index) := shiftB_diff χ w hn j l x
  rw [shift_partial_expand,show shiftPartial χ w j f = _ from
    funext (shift_partial_expand χ w j f)]
  refine Finset.sum_congr rfl fun k _ => congrArg (shiftB χ w i k x * ·) ?_
  rw [partialD,fderiv_fun_sum (A := fun l y => shiftB χ w j l y * partialD l f y)
    (fun l _ => (hB l).mul (hd l)),sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_fun_mul (hB l) (hd l)]
  simp only [add_apply,smul_apply,smul_eq_mul,partialD]
  ring

theorem shift_denom_partial (χ : ShiftCut r) (w : Space) (k : Index) (x : Space) :
    partialD k (fun y => 1 + fderiv ℝ χ.val y w) x =
      ∑ m, wSpatial w m * partialD k (partialD m χ.val) x := by
  have he : (fun y => fderiv ℝ χ.val y w) =
      (fun y => ∑ m, wSpatial w m * partialD m χ.val y) := by
    have hw : w = ∑ m, wSpatial w m • spacePart (basis m) := by
      ext i
      simp [Finset.sum_apply,spacePart,basis,Pi.single_apply]
    funext y
    conv_lhs => rw [hw,map_sum]
    simp only [map_smul,smul_eq_mul,partialD]
  have hd (m : Index) : DifferentiableAt ℝ (partialD m χ.val) x :=
    (dCut χ (spacePart (basis m))).differentiable one_ne_zero x
  rw [partialD, fderiv_fun_add (differentiableAt_const _) ((dCut χ w).differentiable one_ne_zero x),
    fderiv_fun_const, Pi.zero_apply,zero_add,he,
    fderiv_fun_sum (A := fun m y => wSpatial w m * partialD m χ.val y)
      (fun m _ => (differentiableAt_const _).mul (hd m)),sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fderiv_fun_mul (differentiableAt_const _) (hd m),fderiv_fun_const,Pi.zero_apply,
    smul_zero,add_zero]
  rfl

theorem shiftB_partial (χ : ShiftCut r) (w : Space)
    (hn : ∀ x, 1 + fderiv ℝ χ.val x w ≠ 0) (k j l : Index) (x : Space) :
    partialD k (shiftB χ w j l) x =
      -((partialD k (partialD j χ.val) x * (1 + fderiv ℝ χ.val x w) -
        partialD j χ.val x * (∑ m, wSpatial w m * partialD k (partialD m χ.val) x)) /
        (1 + fderiv ℝ χ.val x w)^2) * wSpatial w l := by
  let D := fun y => 1 + fderiv ℝ χ.val y w
  let P := partialD j χ.val
  let Q := fun y => P y / D y
  have hD : ContDiff ℝ 1 D := contDiff_const.add (dCut χ w)
  have hP : ContDiff ℝ 1 P := dCut χ (spacePart (basis j))
  have hQ : ContDiff ℝ 1 Q := hP.div hD hn
  have he : (fun y => Q y * D y) = P := funext fun y => div_mul_cancel₀ _ (hn y)
  have hq : partialD k Q x = (partialD k P x * D x - P x * partialD k D x) / D x ^ 2 := by
    have hd : partialD k P x = Q x * partialD k D x + D x * partialD k Q x := by
      conv_lhs => rw [← he,partialD,fderiv_fun_mul (hQ.differentiable one_ne_zero x)
        (hD.differentiable one_ne_zero x)]
      rfl
    have h0 : D x ≠ 0 := hn x
    rw [hd]
    unfold Q
    field_simp
    ring
  rw [← shift_denom_partial χ w k x]
  change partialD k (fun y => basis j l - Q y * wSpatial w l) x =
    -((partialD k P x * D x - P x * partialD k D x) / D x ^ 2) * wSpatial w l
  rw [← hq,partialD, fderiv_fun_sub (differentiableAt_const _)
    ((hQ.differentiable one_ne_zero x).fun_mul (differentiableAt_const (wSpatial w l))),
    fderiv_fun_mul (hQ.differentiable one_ne_zero x) (differentiableAt_const _)]
  simp only [fderiv_fun_const,Pi.zero_apply,smul_zero,zero_add,zero_sub,neg_apply,
    smul_apply,smul_eq_mul,partialD]
  ring

end Dust.Spectral.Spatial
