import Ring.DiskTurn
import Ring.LinearMotion

noncomputable section
open Real Dust.Clock Dust.Finite Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 800000

def readComplex (h : 1 < a) (x : XY) : DiskVector h →L[ℝ] ℂ :=
  let ev := (realAt h (Finite.xy.symm x)).comp (extendH h)
  let fst := ev.comp (ContinuousLinearMap.fst ℝ (DiskH h) (DiskH h))
  let snd := ev.comp (ContinuousLinearMap.snd ℝ (DiskH h) (DiskH h))
  fst.smulRight (1:ℂ) + snd.smulRight Complex.I

lemma readComplex_apply (h : 1 < a) (x : XY) (V : DiskVector h) :
    readComplex h x V = asC (vectorValue h V x) := by
  change (diskValue h V.1 x) • (1:ℂ) + (diskValue h V.2 x) • Complex.I = _
  rw [Complex.real_smul,Complex.real_smul,mul_one]
  exact Complex.re_add_im (asC (vectorValue h V x))

def spinVector (h : 1 < a) (k : ℤ) (V : DiskVector h) (θ : ℝ) : DiskVector h :=
  let c := circleMap 0 1 θ ^ (-k)
  let A := diskTurn h θ V.1
  let B := diskTurn h θ V.2
  (c.re • A - c.im • B,c.re • B + c.im • A)

lemma spin_cont (h : 1 < a) (k : ℤ) (V : DiskVector h) : Continuous (spinVector h k V) := by
  have hc := (continuous_circleMap 0 1).zpow₀ (-k) (fun _ => Or.inl (by simp))
  have ha := diskTurn_continuous h V.1
  have hb := diskTurn_continuous h V.2
  exact ((hc.re.smul ha).sub (hc.im.smul hb)).prodMk ((hc.re.smul hb).add (hc.im.smul ha))

lemma spin_apply (h : 1 < a) (k : ℤ) (V : DiskVector h) (θ : ℝ) {x : XY}
    (hx : x ∈ closedRegion 2) :
    readComplex h x (spinVector h k V θ) = circleMap 0 1 θ ^ (-k) *
      asC (vectorValue h V (turnXY θ x)) := by
  rw [readComplex_apply]
  have ht (v : DiskH h) := diskTurn_value h θ v x hx
  unfold diskValue at ht
  apply Complex.ext <;>
    simp [spinVector,asC,vectorValue,diskValue,ht,Complex.mul_re,Complex.mul_im]

def waveDisk (h : 1 < a) (k : ℤ) (V : DiskVector h) : DiskVector h :=
  (2*π)⁻¹ • (∫ θ in (0:ℝ)..2*π, spinVector h k V θ)

lemma wave_read (h : 1 < a) (k : ℤ) (V : DiskVector h) {x : XY} (hx : x ∈ closedRegion 2) :
    asC (vectorValue h (waveDisk h k V) x) =
      ((2*π:ℝ):ℂ)⁻¹ * (∫ θ in (0:ℝ)..2*π, circleMap 0 1 θ ^ (-k) *
        asC (vectorValue h V (turnXY θ x))) := by
  rw [← readComplex_apply,waveDisk,map_smul,Complex.real_smul,Complex.ofReal_inv,
    ← (readComplex h x).intervalIntegral_comp_comm ((spin_cont h k V).intervalIntegrable _ _)]
  simp_rw [fun θ => spin_apply h k V θ hx]

end Dust.Spectral
