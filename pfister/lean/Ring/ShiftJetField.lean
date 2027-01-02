import Ring.ShiftSecond
import Ring.ZoomSource
noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
variable {r : ℝ}

def shiftLinear (χ : ShiftCut r) (w x : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space -
    ((1 + fderiv ℝ χ.val x w)⁻¹ • fderiv ℝ χ.val x).smulRight w

theorem shift_linear_eq (χ : ShiftCut r) (w x v : Space) :
    shiftLinear χ w x v = shiftDir χ w x v := by
  simp [shiftLinear,shiftDir,div_eq_mul_inv,mul_comm]

def shiftJetField (χ : ShiftCut r) (w : Space) (G : Metric) (x : Space) : Metric :=
  fun z i j => fderiv ℝ (fun q => G q i j) x (shiftLinear χ w x z)

theorem shift_jet_eq (χ : ShiftCut r) (w : Space) (G : Metric) (x : Space)
    (d i j : Index) :
    partialD d (fun z => shiftJetField χ w G x z i j) 0 =
      shiftPartial χ w d (fun z => G z i j) x := by
  let L := (fderiv ℝ (fun q => G q i j) x).comp (shiftLinear χ w x)
  change fderiv ℝ L 0 (spacePart (basis d)) = _
  rw [L.fderiv]
  unfold L
  rw [ContinuousLinearMap.comp_apply,shift_linear_eq]
  rfl

theorem shift_quad_eq (χ : ShiftCut r) {w : Space} (g : Metric) (x : Space)
    (hn : 1 + fderiv ℝ χ.val x w ≠ 0)
    (hg : ∀ i j, ContDiff ℝ 2 (fun q => g q i j)) (I : Tensor) (i j : Index) :
    quadRic (shiftJetField χ w (g ∘ shiftPoint χ w) x) I i j 0 =
      quadRic g I i j (shiftPoint χ w x) := by
  have h (d a b : Index) :
      partialD d (fun z => shiftJetField χ w (g ∘ shiftPoint χ w) x z a b) 0 =
        1 * partialD d (fun z => g z a b) (shiftPoint χ w x) := by
    rw [shift_jet_eq,one_mul]
    exact shift_partial_eq χ w d ((hg a b).differentiable (by norm_num)) x hn
  simpa using quad_transport h I i j

end Dust.Spectral.Spatial
