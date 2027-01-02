import Ring.Laps
import Ring.Clock
import Ring.ClosedTube

noncomputable section
namespace Dust
open Real
variable {F : Fields} {T : Tube}

theorem spin_base (T : Tube) (a : Disk) (θ : ℝ) :
    spin θ (T.point a 0) = T.point a θ := by
  ext i
  fin_cases i <;> simp [spin, Tube.point, cylinder, xy, rotation, mul_comm]

theorem flow_rotation (a : Disk) (θ : ℝ)
    (hs : ∀ θ, ∀ x ∈ F.support, F.u (spin θ x) = liftSpin θ (F.u x))
    (hb : T.point a 0 ∈ F.support) :
    let v := F.u (T.point a 0)
    F.u (T.point a θ) = ![v 0, cos θ * v 1 - sin θ * v 2, sin θ * v 1 + cos θ * v 2, v 3] := by
  rw [← spin_base T a θ, hs θ _ hb]
  ext i
  fin_cases i <;> rfl

def worldline (τ : ℝ → ℝ) (d : ℝ → Disk) (φ : ℝ → ℝ) (s : ℝ) : Vec :=
  ![τ s, d s 0 * cos (φ s), d s 0 * sin (φ s), d s 1]

theorem worldline_deriv {τ φ : ℝ → ℝ} {d : ℝ → Disk} {s : ℝ} {v : Vec}
    (hτ : HasDerivAt τ (v 0) s)
    (hd : HasDerivAt d (![v 1,v 3] : Disk) s)
    (hr : 0 < d s 0)
    (hφ : HasDerivAt φ (v 2 / d s 0) s) :
    HasDerivAt (worldline τ d φ)
      (![v 0, cos (φ s) * v 1 - sin (φ s) * v 2,
      sin (φ s) * v 1 + cos (φ s) * v 2, v 3] : Vec) s := by
  have h : HasDerivAt (fun t => d t 0) (v 1) s := hasDerivAt_pi.mp hd 0
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hτ
  · convert h.mul hφ.cos using 1
    · rfl
    simp
    field_simp
    ring
  · convert h.mul hφ.sin using 1
    · rfl
    simp
    field_simp
  · exact hasDerivAt_pi.mp hd 1

private theorem continuous_base (d : ℝ → Disk) (hd : Continuous d) :
    Continuous (fun s => cylinder (d s) 0) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cylinder] <;> fun_prop

/-- Coordinate time follows a fixed-radius label lap. Its proper-time clock
is complete by periodicity, and the azimuth is an integral along that clock. -/
theorem complete_flow
    (hu : ∀ i, Continuous (fun x => F.u x i))
    (hf : ∀ x ∈ F.support, 0 < F.u x 0)
    (hs : ∀ θ, ∀ x ∈ F.support, F.u (spin θ x) = liftSpin θ (F.u x))
    (ht : ∀ x, x ∈ F.support ↔ ∃ a θ, radiusSq a ≤ 1 ∧ T.point a θ = x)
    (hc : ∀ a, radiusSq a ≤ 1 → ∀ θ, projected F T a θ =
      F.u (T.point a θ) 0 • fderiv ℝ T.X a (T.turn a)) :
    ∀ x ∈ F.support, ∃ γ : ℝ → Vec, spacePart (γ 0) = x ∧
      ∀ s, spacePart (γ s) ∈ F.support ∧ HasDerivAt γ (F.u (spacePart (γ s))) s := by
  intro x hx
  obtain ⟨a,θ,ha,rfl⟩ := (ht x).mp hx
  let b := T.lap a
  let D := fun t => T.X (b t)
  have hb (t : ℝ) : radiusSq (b t) ≤ 1 := by simpa [b, Tube.lap,rotation_radius] using ha
  have hmem (t α : ℝ) : T.point (b t) α ∈ F.support :=
    (ht _).mpr ⟨_,_,hb t,rfl⟩
  have hD (t : ℝ) : HasDerivAt D (fderiv ℝ T.X (b t) (T.turn (b t))) t :=
    ((T.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (T.lap_deriv a t)
  have hd : Continuous D := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  let vel := fun t => F.u (T.point (b t) 0)
  have hv (i : Index) : Continuous (fun t => vel t i) := (hu i).comp (continuous_base D hd)
  obtain ⟨P,hP,hper⟩ := T.closed_lap a ha
  have hvp : Function.Periodic (fun t => vel t 0) P := by
    intro t
    simp only [vel,b,Tube.point,hper t]
  obtain ⟨τ,hτ,hτ'⟩ := exists_clock (hv 0) (fun t => hf _ (hmem t 0)) hP hvp
  have hτc : Continuous τ := continuous_iff_continuousAt.mpr fun s => (hτ' s).continuousAt
  let w := fun s => vel (τ s) 2 / D (τ s) 0
  have hr (s : ℝ) : 0 < D (τ s) 0 := T.offAxis _ (hb _)
  have hw : Continuous w :=
    ((hv 2).comp hτc).div ((continuous_apply 0).comp (hd.comp hτc)) (fun s => (hr s).ne')
  let φ := fun s => θ + ∫ r in (0 : ℝ)..s, w r
  have hφ (s : ℝ) : HasDerivAt φ (w s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 s)
      hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt).const_add θ
  have hφ0 : φ 0 = θ := by simp [φ]
  let γ := worldline τ (D ∘ τ) φ
  have he (s : ℝ) : spacePart (γ s) = T.point (b (τ s)) (φ s) := by
    ext i
    fin_cases i <;> rfl
  refine ⟨γ,by rw [he,hτ,hφ0]; simp [b],?_⟩
  intro s
  rw [he]
  refine ⟨hmem _ _,?_⟩
  have hrad : HasDerivAt (D ∘ τ) (![vel (τ s) 1,vel (τ s) 3] : Disk) s := by
    have h := (hD (τ s)).scomp s (hτ' s)
    have eq := hc _ (hb (τ s)) 0
    simp only [projected,cos_zero,sin_zero,one_mul,zero_mul,add_zero] at eq
    rw [eq]
    exact h
  rw [flow_rotation _ _ hs (hmem _ 0)]
  exact worldline_deriv (v := vel (τ s)) (hτ' s) hrad (hr s) (hφ s)

theorem complete_of_interior
    (hu : ∀ i, Continuous (fun x => F.u x i))
    (hf : ∀ x ∈ F.support, 0 < F.u x 0)
    (hs : ∀ θ, ∀ x ∈ F.support, F.u (spin θ x) = liftSpin θ (F.u x))
    (hi : ∀ x, 0 < F.rho x ↔ ∃ a θ, radiusSq a < 1 ∧ T.point a θ = x)
    (hc : ∀ a, radiusSq a ≤ 1 → ∀ θ, projected F T a θ =
      F.u (T.point a θ) 0 • fderiv ℝ T.X a (T.turn a)) :
    ∀ x ∈ F.support, ∃ γ : ℝ → Vec, spacePart (γ 0) = x ∧
      ∀ s, spacePart (γ s) ∈ F.support ∧ HasDerivAt γ (F.u (spacePart (γ s))) s :=
  complete_flow hu hf hs (closedTube_of_interior hi) hc

end Dust
#print axioms Dust.complete_flow
#print axioms Dust.complete_of_interior
