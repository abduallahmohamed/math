import Ring.TraceEnergy
import Ring.TraceWindow
import Ring.TubeRelative

noncomputable section
open Filter Topology Dust.Finite Dust.Clock
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {ε : ℝ} {Y : XY → XY}

theorem tube_window_bounds_three (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (p : Space) (h : rad (tubeLabel ε Y p) ≤ 3) : 1/2 ≤ cylR p ∧ radial p ≤ 2 := by
  let z := sectionAt ε p
  have hz : rad z ≤ 3 := by
    have hf : ∀ q, 3 < rad q → deform Y q = q := fun q hq => by simp [deform,hy.outside q hq]
    have ht := inside_of_fixed hy.small.left.injective hf h
    rw [tubeLabel,← undo_section he hy,hy.small.right] at ht
    exact ht
  have hsq : z.1^2 + z.2^2 ≤ 3^2 := (Real.sqrt_le_iff.mp hz).2
  have hb : -3 ≤ z.1 := by nlinarith [sq_nonneg z.2]
  have hc : z.1 ≤ 3 := by nlinarith [sq_nonneg z.2]
  have hx : 1 + ε*z.1 = cylR p := section_radius he.1 _
  constructor
  · nlinarith [he.1,he.2]
  have hv : cylR p ≤ 3/2 := by nlinarith [he.1,he.2]
  have hw : ε*z.2 = p 2 := mul_div_cancel₀ _ he.1.ne'
  have hb' : -3 ≤ z.2 := by nlinarith [sq_nonneg z.1]
  have hc' : z.2 ≤ 3 := by nlinarith [sq_nonneg z.1]
  have ht : (p 2)^2 ≤ 1 := by
    have hl : -1 ≤ p 2 := by nlinarith [he.1,he.2]
    have hu : p 2 ≤ 1 := by nlinarith [he.1,he.2]
    nlinarith
  have hh : (p 0)^2 + (p 1)^2 ≤ (3/2)^2 := (Real.sqrt_le_iff.mp hv).2
  change Real.sqrt ((p 0)^2 + (p 1)^2 + (p 2)^2) ≤ 2
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩

private def direction_cut (ε : ℝ) (χ : TraceCut) (i : Fin 3) : TraceCut where
  val := χ.val * fun p => if i = 2 then ε else ε * (p i / cylR p)
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : 0 < cylR p
    · apply χ.smooth.contDiffAt.mul
      by_cases hi : i = 2
      · simp only [hi, ↓reduceIte]
        exact contDiffAt_const
      simp only [ite_eq_right hi]
      have hn : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by intro hz; simp [cylR,hz] at hp
      have hr : ContDiffAt ℝ ∞ cylR p := by unfold cylR; fun_prop (disch := exact hn)
      exact contDiffAt_const.mul ((by fun_prop : ContDiffAt ℝ ∞ (fun q : Space => q i) p).div hr hp.ne')
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    apply notMem_tsupport_iff_eventuallyEq.mp
    exact fun h => hp (χ.supp (tsupport_mul_subset_left h)).1
  compact := χ.compact.mul_right
  supp := tsupport_mul_subset_left.trans χ.supp

/-- Lift either component of a supported label displacement with a smooth
spatial multiplier. The horizontal unit vector is needed only off the axis. -/
theorem turn_direction (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) (i : Fin 3) :
    ∃ χ : TraceCut, ∀ (u : XY → XY), (∀ a, 3 < rad a → u a = 0) → ∀ p,
      variation ε u (revolve ε (undo Y) p) i =
        χ.val p * (if i = 2 then (u (tubeLabel ε Y p)).2 else (u (tubeLabel ε Y p)).1) := by
  obtain ⟨χ,hχ⟩ := trace_window
  refine ⟨direction_cut ε χ i, ?_⟩
  intro u hu p
  by_cases hp : 3 < rad (tubeLabel ε Y p)
  · have hz := hu _ hp
    rw [variation_vanish (x := revolve ε (undo Y) p) hz, hz]
    simp
  obtain ⟨hl,hr⟩ := tube_window_bounds_three he hy p (le_of_not_gt hp)
  have ht := tube_relative_formula he hy (u + Y) p
  rw [tube_relative he hy, add_sub_cancel_right, undo_section he hy] at ht
  rw [ht]
  fin_cases i <;> simp [direction_cut,hχ p hl hr,tubeLabel] <;> ring

end Dust.Spectral.Spatial
