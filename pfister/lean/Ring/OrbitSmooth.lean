import Ring.OrbitKick
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

private lemma orbit_inverse {g : Metric} {x : Space}
    (hg : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) x) (hn : (g x).det ≠ 0) (i j : Index) :
    ContDiffAt ℝ ∞ (fun y => (g y)⁻¹ i j) x := by
  have hd := tensor_det_smooth (G:=g) hg
  have ha : ContDiffAt ℝ ∞ (fun y => (g y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply tensor_det_smooth (G:=fun y => (g y).updateRow j (Pi.single i 1))
    intro k l
    by_cases h : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    simp only [Matrix.updateRow_ne h]
    exact hg k l
  simp only [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]
  exact (hd.inv hn).mul ha

private lemma orbit_connection {U : Metric} {δ : ℝ} {x : Space}
    (hu : ∀ i j, ContDiffAt ℝ ∞ (fun y => U y i j) x)
    (hn : (trialMetric δ U x).det ≠ 0) (i j k : Index) :
    ContDiffAt ℝ ∞ (fun y => scaledΓ U (trialMetric δ U y)⁻¹ y i j k) x := by
  have hi := orbit_inverse (g:=trialMetric δ U)
    (perturbed_smooth (H:=U) (contDiffAt_const (c:=δ)) hu) hn
  have hd (a b c : Index) : ContDiffAt ℝ ∞ (partialD a (fun y => U y b c)) x :=
    ((hu b c).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  unfold scaledΓ
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro l _
  exact (hi i l).mul (((hd j l k).add (hd k l j)).sub (hd l j k))

theorem orbitField_smooth {δ ε t : ℝ} {U : Metric} {p : ℝ × OrbitState} :
    let R := 1 + ε * p.2.1.1
    let x : Space := ![R,0,ε * p.2.1.2]
    let V := Real.sqrt (speedSq (p.1,0)) • p.2.2
    RelMotion.ClockRegion δ R V (U x) → (trialMetric δ U x).det ≠ 0 →
    (∀ i j, ContDiffAt ℝ ∞ (fun q => U q i j) x) →
      ContDiffAt ℝ ∞ (Function.uncurry (orbitField δ ε t U)) p := by
  intro R x V hc hn hu
  let r := fun q : ℝ × OrbitState => 1 + ε * q.2.1.1
  let X := fun q : ℝ × OrbitState => (![r q,0,ε * q.2.1.2] : Space)
  let S := fun q : ℝ × OrbitState => speedSq (q.1,0)
  let A := fun q : ℝ × OrbitState => √(S q) • q.2.2
  let b := fun q => rateAt δ (r q) (√(t/ε)) (A q) (U (X q))
  let v := fun q => RelMotion.velocity δ (r q) (b q) (A q)
  let g := fun q => scaledΓ U (trialMetric δ U (X q))⁻¹ (X q)
  have hr : ContDiffAt ℝ ∞ r p := by unfold r; fun_prop
  have hx : ContDiffAt ℝ ∞ X p := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp [X] <;> fun_prop
  have hs : ContDiffAt ℝ ∞ S p :=
    (Clock.speed_smooth.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt
  have h0 : S p ≠ 0 := (clock_positive _).ne'
  have hA : ContDiffAt ℝ ∞ A p := (hs.sqrt h0).smul contDiffAt_snd.snd
  have hU (i j : Index) : ContDiffAt ℝ ∞ (fun q => U (X q) i j) p := (hu i j).comp (f := X) p hx
  have hb : ContDiffAt ℝ ∞ b p :=
    (clock_regular (H:=U ∘ X) (contDiffAt_const (c:=δ)) hr
      (contDiffAt_const (c:=√(t/ε))) hA hU hc).2.1
  have hv (i : Index) : ContDiffAt ℝ ∞ (fun q => v q i) p :=
    RelMotion.velocity_smooth (contDiffAt_const (c:=δ)) hr hb hA i
  have hg (i j k : Index) : ContDiffAt ℝ ∞ (fun q => g q i j k) p :=
    (orbit_connection hu hn i j k).comp (f := X) p hx
  have ha (i : Index) : ContDiffAt ℝ ∞ (fun q => RelMotion.project (g q) (v q) i) p := by
    unfold RelMotion.project
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.sum
    intro k _
    exact (((hg i j k).sub ((hv i).mul (hg 0 j k))).mul (hv j)).mul (hv k)
  have hf : ContDiffAt ℝ ∞
      (fun q => RelMotion.force U (trialMetric δ U (X q))⁻¹ (X q) ε δ (r q) (b q) (A q)) p :=
    ((contDiffAt_const.mul (ha 1)).sub ((contDiffAt_const.mul hr).mul (hb.pow 2))).prodMk
      (contDiffAt_const.mul (ha 3))
  exact contDiffAt_snd.snd.prodMk ((hs.inv h0).neg.smul hf)

end Dust.Spectral
