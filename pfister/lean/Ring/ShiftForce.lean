import Ring.ExtendedBranch

noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Set
namespace Dust.Spectral

/-- Simultaneous translation of the label weight and physical placement.
Only the placement on the shifted support needs to agree. -/
theorem signedField_shift {s : Set XY} (hs : MeasurableSet s)
    {u v : XY → XY} {w : XY → ℝ} {a : XY} (hw : Measurable w)
    (h₀ : Function.support w ⊆ s)
    (h₁ : Function.support (fun x => w (x+a)) ⊆ s)
    (hu : ∀ x, w (x+a) ≠ 0 → deform v x = deform u (x+a))
    (U : XY → Scalar) (p : XY) :
    signedField v s (fun x => w (x+a)) U p = signedField u s w U p := by
  have aux (f : ℝ → ℝ) (hf : Measurable f) (hp : ∀ t, 0 ≤ f t) (hz : f 0 = 0) :
      physical (labelMass s (fun x => f (w (x+a)))) (fun i : s => deform v i) U p =
      physical (labelMass s (fun x => f (w x))) (fun i : s => deform u i) U p := by
    have hm : Measurable (fun x : XY => f (w (x+a))) :=
      hf.comp (hw.comp (measurable_id.add measurable_const))
    rw [physical_integral hs hm (fun _ _ => hp _),
      physical_integral hs (show Measurable (fun x => f (w x)) from hf.comp hw) (fun _ _ => hp _),
      setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [← integral_add_right_eq_self (fun x => f (w x) * sample (deform u) U x p) a]
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : w (x+a) = 0
      · simp [h,hz]
      simp [sample,hu x h]
    · intro x hx
      have h : w x = 0 := Function.notMem_support.mp (mt (@h₀ x) hx)
      simp [h,hz]
    · intro x hx
      have h : w (x+a) = 0 := Function.notMem_support.mp (mt (@h₁ x) hx)
      simp [h,hz]
  exact congrArg₂ (· - ·)
    (aux (fun t => max t 0) (by fun_prop) (fun _ => le_max_right _ _) (by simp))
    (aux (fun t => max (-t) 0) (by fun_prop) (fun _ => le_max_right _ _) (by simp))

def weightedRingField (e : ℝ) (u : XY → XY) (w : XY → ℝ) (x : XY) : XY :=
  (signedField u (closedRegion (3/2)) w (radialPart e 1 0) (deform u x),
   signedField u (closedRegion (3/2)) w (radialPart e 0 1) (deform u x))

lemma density_shift_support {a : XY} (ha : rad a ≤ 1/2) :
    Function.support (fun x => density (x+a)) ⊆ closedRegion (3/2) := by
  intro x hx
  have h : rad (x+a) < 1 := by
    by_contra! he
    exact hx (normalizedWeight_spec.1.vacuum _ he)
  have ht : rad x ≤ rad (x+a) + rad a := by
    simp only [← asC_norm]
    have he : asC x = asC (x+a) - asC a := by
      apply Complex.ext <;> simp [asC]
    exact he ▸ norm_sub_le _ _
  change x.1^2+x.2^2 ≤ (3/2:ℝ)^2
  exact (Real.sqrt_le_iff.mp (show rad x ≤ 3/2 by linarith)).2

theorem ringField_shift {u v : XY → XY} {a x : XY} (ha : rad a ≤ 1/2)
    (hu : ∀ y, density (y+a) ≠ 0 → deform v y = deform u (y+a))
    (hx : deform v x = deform u (x+a)) (e : ℝ) :
    weightedRingField e v (fun y => density (y+a)) x = ringField e u (x+a) := by
  have he := signedField_shift (measurableSet_closedRegion _) Clock.density_smooth.continuous.measurable
    density_support (density_shift_support ha) hu
  unfold weightedRingField ringField
  rw [hx,he,he]

theorem ringField_translate (u : XY → XY) {a : XY} (ha : rad a ≤ 1/2) (e : ℝ) (x : XY) :
    weightedRingField e (fun y => a + u (y+a)) (fun y => density (y+a)) x =
      ringField e u (x+a) := by
  apply ringField_shift ha
  · intro y _
    simp [deform,add_assoc]
  simp [deform,add_assoc]

/-- Covariance of both components, including the centrifugal term.
The shift is in the arguments of the placement, not just its displacement. -/
theorem ringForce_shift {u v : XY → XY} {a x : XY} (ha : rad a ≤ 1/2)
    (hu : ∀ y, density (y+a) ≠ 0 → deform v y = deform u (y+a))
    (hx : deform v x = deform u (x+a)) (e t : ℝ) :
    weightedRingField e v (fun y => density (y+a)) x - (t / (1+e*(deform v x).1)^3,0) =
      ringField e u (x+a) - (t / (1+e*(deform u (x+a)).1)^3,0) := by
  rw [ringField_shift ha hu hx,hx]

end Dust.Spectral
