import Ring.ShiftIntegral
import Ring.ShiftRingCont
import Ring.ShiftRingBound
import Ring.DiskEverywhere
noncomputable section
open Dust.Finite Dust.Clock Dust.Spin MeasureTheory Set
namespace Dust.Spectral
variable {u : XY → XY} {k : NNReal} {e a b t : ℝ}
set_option maxHeartbeats 900000

theorem ring_integral (hc : LocalChart u k (closedRegion (3/2)))
    (he : e ∈ Ioc (0:ℝ) (1/24)) (hab : a^2+b^2 ≤ 1) :
    (∀ x ∈ closedRegion 2, Integrable (fun y =>
      density y * sample (deform u) (radialPart e a b) y (deform u x))) ∧
    ContinuousOn (fun x => signedField u (closedRegion (3/2)) density
      (radialPart e a b) (deform u x)) (closedRegion 2) := by
  obtain ⟨C,hb⟩ := shifted_bound hc he hab
  exact shifted_integral (hc.ring_sample he.1 he.2 hab).meas hb
    (fun _ hz => shifted_cont hc he hz)

theorem ringField_cont (hc : LocalChart u k (closedRegion (3/2)))
    (he : e ∈ Ioc (0:ℝ) (1/24)) :
    ContinuousOn (ringField e u) (closedRegion 2) :=
  (ring_integral hc he (a:=1) (b:=0) (by norm_num)).2.prodMk
    (ring_integral hc he (a:=0) (b:=1) (by norm_num)).2

lemma second_turn_cont {f : XY → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (turnD (turnD f)) :=
  ((turnD_c1 hf).continuous_fderiv (by norm_num)).clm_apply
    (continuous_snd.neg.prodMk continuous_fst)

def PointBalance (e : ℝ) (u : XY → XY) (t : ℝ) : Prop :=
  ∀ x ∈ closedRegion 2, speedSq x • turnAccel (deform u) x + ringField e u x =
    (t / (1+e*(deform u x).1)^3,0)

theorem NewtonBalance.everywhere (hb : NewtonBalance e u t) (he : e ∈ Ioc (0:ℝ) (1/24))
    (hu : ContDiff ℝ 2 u) : PointBalance e u t := by
  obtain ⟨⟨_,hc⟩,_,ha⟩ := hb
  have hx : ContDiff ℝ 2 (deform u) := contDiff_id.add hu
  have hd : Continuous (turnAccel (deform u)) :=
    (second_turn_cont hx.fst).prodMk (second_turn_cont hx.snd)
  have hl := (Clock.speed_smooth.continuous.smul hd).continuousOn.add (ringField_cont hc he)
  have hr : ContinuousOn (fun x => (t / (1+e*(deform u x).1)^3,(0:ℝ))) (closedRegion 2) := by
    refine (continuousOn_const.div ((continuous_const.add
      (continuous_const.mul hx.continuous.fst)).pow 3).continuousOn ?_).prodMk continuousOn_const
    intro x h
    exact pow_ne_zero _ (lt_of_lt_of_le (by norm_num) (chart_radius hc he h)).ne'
  exact fun _ h => disk_everywhere hl hr ha h

end Dust.Spectral
