import Ring.ShiftCut
noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 500000
variable {r : ℝ}

def shiftPoint (χ : ShiftCut r) (w x : Space) : Space := x + χ.val x • w

def shiftDir (χ : ShiftCut r) (w x v : Space) : Space :=
  v - (fderiv ℝ χ.val x v / (1 + fderiv ℝ χ.val x w)) • w

theorem shift_dir_inverse (χ : ShiftCut r) (w x v : Space)
    (hn : 1 + fderiv ℝ χ.val x w ≠ 0) :
    fderiv ℝ (shiftPoint χ w) x (shiftDir χ w x v) = v := by
  have h := (hasFDerivAt_id (𝕜:=ℝ) x).fun_add
    (((χ.hd.differentiable (by simp)) x).hasFDerivAt.smul_const w)
  unfold shiftPoint
  change fderiv ℝ (fun q => id q + χ.val q • w) x _ = _
  rw [h.fderiv]
  let A := fderiv ℝ χ.val x
  change shiftDir χ w x v + A (shiftDir χ w x v) • w = v
  have he : A (shiftDir χ w x v) = A v / (1 + A w) := by
    change A (v - (A v / (1 + A w)) • w) = _
    rw [map_sub,map_smul,smul_eq_mul]
    change 1 + A w ≠ 0 at hn
    field_simp
    ring
  rw [he]
  exact sub_add_cancel _ _

def shiftPartial (χ : ShiftCut r) (w : Space) (i : Index) (f : Space → ℝ) (x : Space) :=
  fderiv ℝ f x (shiftDir χ w x (spacePart (basis i)))

theorem shift_partial_eq (χ : ShiftCut r) (w : Space) (i : Index) {f : Space → ℝ}
    (hf : Differentiable ℝ f) (x : Space) (hn : 1 + fderiv ℝ χ.val x w ≠ 0) :
    shiftPartial χ w i (f ∘ shiftPoint χ w) x = partialD i f (shiftPoint χ w x) := by
  have hd : Differentiable ℝ (shiftPoint χ w) := differentiable_id.add
    ((χ.hd.differentiable (by simp)).smul_const w)
  rw [shiftPartial,fderiv_comp x (hf _) (hd x),ContinuousLinearMap.comp_apply,
    shift_dir_inverse χ w x _ hn]
  rfl

end Dust.Spectral.Spatial
