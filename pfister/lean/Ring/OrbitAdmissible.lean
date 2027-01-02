import Ring.OrbitKick
import Ring.ClockRegular

noncomputable section
open Dust.Finite Dust.Clock Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 450000

theorem orbit_admissible {δ ε : ℝ} {U : Metric} {p : ℝ × OrbitState} :
    let R := 1 + ε * p.2.1.1
    let x : Space := ![R,0,ε * p.2.1.2]
    let V := Real.sqrt (speedSq (p.1,0)) • p.2.2
    RelMotion.ClockRegion δ R V (U x) → (trialMetric δ U x).det ≠ 0 →
    (∀ i j, ContDiffAt ℝ ∞ (fun q => U q i j) x) →
    ∀ᶠ q in 𝓝 p,
      let R' := 1 + ε * q.2.1.1
      let x' : Space := ![R',0,ε * q.2.1.2]
      let V' := Real.sqrt (speedSq (q.1,0)) • q.2.2
      RelMotion.ClockRegion δ R' V' (U x') ∧ (trialMetric δ U x').det ≠ 0 := by
  intro R x V hc hn hu
  let r := fun q : ℝ × OrbitState => 1 + ε * q.2.1.1
  let X := fun q : ℝ × OrbitState => (![r q,0,ε * q.2.1.2] : Space)
  let v := fun q : ℝ × OrbitState => Real.sqrt (speedSq (q.1,0)) • q.2.2
  have hr : ContDiffAt ℝ ∞ r p := by unfold r; fun_prop
  have hx : ContDiffAt ℝ ∞ X p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hr
    · exact contDiffAt_const
    · exact contDiffAt_const.mul contDiffAt_snd.fst.snd
  have hs : ContDiff ℝ ∞ (fun a => Real.sqrt (speedSq a)) :=
    speed_smooth.sqrt (fun a => (clock_positive a).ne')
  have hv : ContDiffAt ℝ ∞ v p :=
    (hs.contDiffAt.comp p (contDiffAt_fst.prodMk contDiffAt_const)).smul contDiffAt_snd.snd
  have hh (i j : Index) : ContDiffAt ℝ ∞ (fun q => U (X q) i j) p :=
    (hu i j).comp p (g := fun y => U y i j) hx
  have hd : ContDiffAt ℝ ∞ (fun _ : ℝ × OrbitState => δ) p := contDiffAt_const
  obtain ⟨ha,hc',_⟩ := RelMotion.coeff_smooth hd hr hv (H := U ∘ X) hh
  have ht := RelMotion.tensor_det_smooth (RelMotion.perturbed_smooth hd (H := U ∘ X) hh)
  exact ((ha.continuousAt.eventually (gt_mem_nhds hc.1)).and
    (hc'.continuousAt.eventually (lt_mem_nhds hc.2))).and (ht.continuousAt.eventually_ne hn)

end Dust.Spectral
