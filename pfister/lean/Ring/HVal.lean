import Ring.VacuumModel
import Ring.SpatialAlgebra
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

abbrev HVal := ℝ × Coeff

def hConst : ℝ →L[ℝ] HVal := ContinuousLinearMap.inl ℝ _ _
def hPure : Coeff →L[ℝ] HVal := ContinuousLinearMap.inr ℝ _ _

def hRead (x : Space) : HVal →ₗ[ℝ] ℂ where
  toFun a := (a.1 : ℂ) + sobolevEmbed (s:=2) (by norm_num) a.2 (WithLp.toLp 2 x)
  map_add' a b := by simp; ring
  map_smul' t a := by simp [Complex.real_smul]

@[simp] theorem hRead_const (x : Space) (c : ℝ) : hRead x (hConst c) = (c : ℂ) := by
  change (c:ℂ) + sobolevEmbed (s:=2) (by norm_num) 0 (WithLp.toLp 2 x) = _
  simp

@[simp] theorem hRead_pure (x : Space) (z : Coeff) :
    hRead x (hPure z) = sobolevEmbed (s:=2) (by norm_num) z (WithLp.toLp 2 x) := by
  change ((0:ℝ):ℂ) + sobolevEmbed (s:=2) (by norm_num) z (WithLp.toLp 2 x) = _
  simp

def hMul : HVal →L[ℝ] HVal →L[ℝ] HVal :=
  let A := ContinuousLinearMap.fst ℝ ℝ Coeff
  let B := ContinuousLinearMap.snd ℝ ℝ Coeff
  let P := ContinuousLinearMap.lsmul ℝ ℝ (E:=HVal)
  let Q := ContinuousLinearMap.lsmul ℝ ℝ (E:=Coeff)
  let T := strongMul (s:=2) (by norm_num)
  P.comp A + (ContinuousLinearMap.compL ℝ HVal Coeff HVal hPure).comp
    (((Q.comp A).flip.comp B) +
    ((ContinuousLinearMap.compL ℝ HVal Coeff Coeff).flip B).comp (T.comp B))

theorem hMul_apply (a b : HVal) :
    hMul a b = (a.1 * b.1, a.1 • b.2 + (b.1 • a.2 + strongMul (s:=2) (by norm_num) a.2 b.2)) := by
  rw [← add_zero (a.1 * b.1)]
  rfl

@[simp] theorem hRead_mul (x : Space) (a b : HVal) :
    hRead x (hMul a b) = hRead x a * hRead x b := by
  rw [hMul_apply]
  simp [hRead,strongMul_apply,Complex.real_smul]
  ring

end Dust.Spectral.Spatial
