import Ring.HBase
import Ring.HShift
import Ring.HInverse
import Ring.HQuad
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ} (χ : ShiftCut r)

def hFirst (a : ZoomData) (w : Space) (u : Changes) (d i j : Index) : HVal :=
  ∑ l, hMul (hB χ w d l) (hGrad a u l i j)

def hSecond (a : ZoomData) (w : Space) (u : Changes) (d e i j : Index) : HVal :=
  ∑ k, hMul (hB χ w d k) (∑ l,
    (hMul (hBD χ w k e l) (hGrad a u l i j) + hMul (hB χ w e l) (hHess a u k l i j)))

def hRhs (a : ZoomData) (w : Space) (u : Changes) (i j : Index) : HVal :=
  let I := hInverse (hArg a u)
  (∑ d, ∑ e, hMul (hConst (Dust.flat d e)) (hHess a u d e i j)) -
    (∑ d, ∑ e, hMul (I d e) (hSecond χ a w u d e i j)) +
    (2 * a.1.1^2) • hQuad (hFirst χ a w u) I i j

def hVacuum (c : Coeff) : VacuumOp :=
  fun a y d => (hMul (hPure c) (hRhs χ a y.1 y.2 d.1 d.2 - hRhs χ a 0 0 d.1 d.2)).2

theorem h_vacuum_read (c : Coeff) (a : ZoomData) (y : Space × Changes) (d : Slots)
    (x : Space) :
    sobolevEmbed (s:=2) (by norm_num) (hVacuum χ c a y d) (WithLp.toLp 2 x) =
      hRead x (hPure c) * (hRead x (hRhs χ a y.1 y.2 d.1 d.2) -
        hRead x (hRhs χ a 0 0 d.1 d.2)) := by
  rw [← map_sub,← hRead_mul]
  unfold hVacuum
  simp [hRead,hMul_apply,hPure]

end Dust.Spectral.Spatial
