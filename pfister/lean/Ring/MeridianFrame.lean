import Ring.TraceWindow

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial

private def radialFrame (v : Dust.Vec) (p : Space) : Dust.Vec :=
  ![v 0, p 0 / cylR p * v 1 - p 1 / cylR p * v 2,
    p 1 / cylR p * v 1 + p 0 / cylR p * v 2, v 3]

private theorem radialFrame_smooth (v : Dust.Vec) (j : Index)
    (χ : Cut {p : Space | 0 < cylR p ∧ radial p < 4}) :
    ContDiff ℝ ∞ (χ.val * fun p => radialFrame v p j) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < cylR p
  · apply χ.smooth.contDiffAt.mul
    have hn : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := (Real.sqrt_pos.mp hp).ne'
    have hd : ContDiffAt ℝ ∞ cylR p :=
      (show ContDiffAt ℝ ∞ (fun q : Space => q 0 ^ 2 + q 1 ^ 2) p by fun_prop).sqrt hn
    have hx (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : Space => q i / cylR q) p :=
      (show ContDiffAt ℝ ∞ (fun q : Space => q i) p by fun_prop).div hd hp.ne'
    fin_cases j
    · exact contDiffAt_const
    · exact ((hx 0).mul contDiffAt_const).sub ((hx 1).mul contDiffAt_const)
    · exact ((hx 1).mul contDiffAt_const).add ((hx 0).mul contDiffAt_const)
    · exact contDiffAt_const
  have hz : p ∉ tsupport (χ.val * fun q => radialFrame v q j) :=
    fun h => hp (χ.supp (tsupport_mul_subset_left h)).1
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hz)

/-- The angle is needed only pointwise. Its rotation matrix extends smoothly
after cutting off away from the axis. -/
theorem meridian_frame :
    ∃ R : Index → Index → Space → ℝ, (∀ i j, ContDiff ℝ ∞ (R i j)) ∧
      (∀ i j, HasCompactSupport (R i j)) ∧
      ∀ p : Space, 1/2 ≤ cylR p → radial p ≤ 2 →
        ∃ θ : ℝ, spin θ (meridianPoint p) = p ∧ ∀ i j, R i j p = liftSpin θ (basis i) j := by
  obtain ⟨χ,hχ⟩ := trace_window
  refine ⟨fun i j => χ.val * fun p => radialFrame (basis i) p j,
    fun i j => radialFrame_smooth (basis i) j χ, fun _ _ => χ.compact.mul_right, ?_⟩
  intro p hp hq
  let z : ℂ := ⟨p 0,p 1⟩
  have hz : cylR p = ‖z‖ := by simp [cylR,Complex.norm_def,Complex.normSq_apply,z,sq]
  have hr : 0 < cylR p := by linarith
  have hn : z ≠ 0 := norm_pos_iff.mp (hz ▸ hr)
  have hc : Real.cos z.arg = p 0 / cylR p := by rw [hz]; exact Complex.cos_arg hn
  have hs : Real.sin z.arg = p 1 / cylR p := by rw [hz]; exact Complex.sin_arg z
  refine ⟨z.arg,?_,?_⟩
  · ext k
    fin_cases k <;> simp [spin,meridianPoint,rotation,xy,hc,hs,hr.ne']
  intro i j
  simp only [Pi.mul_apply,hχ p hp hq,one_mul]
  fin_cases j <;> simp [radialFrame,liftSpin,spacePart,spin,rotation,xy,hc,hs]

end Dust.Spectral.Spatial
