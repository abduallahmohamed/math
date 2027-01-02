import Ring.BianchiStep
import Ring.GaugeLower
noncomputable section
open scoped Matrix ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1400000

def ricMat (F : Dust.Fields) (x : Space) : Tensor := Matrix.of fun a b => F.ric a b x
def covLow (F : Dust.Fields) (A : Metric) (i : Index) (x : Space) : Tensor :=
  matD i A x - (connMat F i x)ᵀ * A x - A x * connMat F i x
def covUp (F : Dust.Fields) (A : Metric) (i : Index) (x : Space) : Tensor :=
  matD i A x + connMat F i x * A x + A x * (connMat F i x)ᵀ
def covCurv (F : Dust.Fields) (i j k : Index) (x : Space) : Tensor :=
  curvExterior F i j k x -
    (∑ l, F.Γ l i j x • curvMat F l k x) - (∑ l, F.Γ l i k x • curvMat F j l x)
def matContract (I A : Tensor) : ℝ := ∑ a, ∑ b, I a b * A a b
end Dust.Spectral
