import Ring.Geodesic
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}


def velocityCut (a : XY) := smoothTransition (2 - (a.1^2+a.2^2))

lemma velocityCut_one {a : XY} (ha : rad a ≤ 1) : velocityCut a = 1 :=
  smoothTransition.one_of_one_le (by linarith [(sqrt_le_iff.mp ha).2])

lemma velocityCut_zero {a : XY} (ha : 2 ≤ a.1^2+a.2^2) : velocityCut a = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

def cutLabel (ε : ℝ) (W : XY → XY) (v : XY → ℝ) (x : Space) :=
  let a := undo W (sectionAt ε x)
  velocityCut a * v a

lemma cutLabel_smooth (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    {v : XY → ℝ} (hv : ∀ a ∈ closedRegion 2, ContDiffAt ℝ ∞ v a) :
    ContDiff ℝ ∞ (cutLabel ε W v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc : Continuous (sectionAt ε) := by unfold sectionAt cylR; fun_prop
  let A := undo W ∘ sectionAt ε
  have hA : Continuous A := hw.inverse.continuous.comp hc
  have ho : Continuous (fun y => (A y).1^2+(A y).2^2) := by fun_prop
  by_cases ha : A x ∈ closedRegion 2
  · have hr : rad (A x) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num, by
      change (A x).1^2+(A x).2^2 ≤ 2^2 at ha
      linarith⟩
    have hp := meridian_positive hw he hr
    have hx : deform W (A x) = sectionAt ε x := hw.small.right _
    rw [hx,section_radius he.1] at hp
    have hn : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by intro hz; simp [cylR,hz] at hp
    have hd : ContDiffAt ℝ ∞ (sectionAt ε) x := by
      unfold sectionAt cylR
      fun_prop (disch := exact hn)
    have hm : ContDiff ℝ ∞ velocityCut := by
      unfold velocityCut
      exact smoothTransition.contDiff.comp (f:=fun a : XY => 2-(a.1^2+a.2^2)) (by fun_prop)
    exact (hm.contDiffAt.mul (hv _ ha)).comp x (hw.inverse.contDiffAt.comp x hd)
  change ¬ (A x).1^2+(A x).2^2 ≤ 2^2 at ha
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [ho.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge ha))] with y hy
  change velocityCut (A y) * v (A y) = 0
  rw [velocityCut_zero (by linarith),zero_mul]

lemma cutLabel_meridian (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (v : XY → ℝ) {a : XY} (ha : rad a ≤ 1) :
    cutLabel ε W v (atMeridian ε W a) = v a := by
  have hp := meridian_positive hw he (show rad a ≤ 3 by linarith)
  have h : sectionAt ε (atMeridian ε W a) = deform W a := by
    have hx : atMeridian ε W a =
        cylinder ![1 + ε * (deform W a).1,ε * (deform W a).2] 0 := by
      ext i
      fin_cases i <;> simp [atMeridian,cylinder]
    rw [hx,sectionAt_cylinder he.1 _ hp]
  simp only [cutLabel,h,hw.small.left a,velocityCut_one ha,one_mul]
end Dust.Spectral
