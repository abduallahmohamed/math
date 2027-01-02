import Ring.TubeMatter

noncomputable section
open Filter Topology Dust.Finite Dust.Clock
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r ε : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : XY → XY}

def tubeLabel (ε : ℝ) (Y : XY → XY) (p : Space) : XY :=
  sectionAt ε (revolve ε (undo Y) p)

theorem smooth_fixed_patch (hs : 3/2 < s) (hr : 1 ≤ r) (x : E) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hz : ∀ p, r ≤ radial p → f p = 0) :
    LocalPatch hs 0 r x (fun _ => f) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) r)
    intro p hp
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (space_norm_le_radial p).trans (le_of_not_gt fun h => hp (hz p h.le))
  obtain ⟨A,hA⟩ := smooth_coord hs (Complex.ofRealCLM.contDiff.comp (hf.comp L.contDiff))
    ((hc.comp_homeomorph L.toHomeomorph).comp_left rfl)
  refine ⟨fun _ => (A,0),contDiffAt_const,Eventually.of_forall fun _ => ⟨fun p _ => hA p,?_⟩⟩
  intro j p hl _
  have h := dyad_bound hr j
  have hd : 0 ≤ dyad r j := by linarith
  have hp : r ≤ radial (dyad r j • p.ofLp) := by
    rw [radial_scale,abs_of_nonneg hd]
    exact h.trans (le_mul_of_one_le_right hd hl)
  simp [rescale,hz _ hp]

/-- The label map itself need not be smooth on the axis. The supported label
profile vanishes on a neighborhood of every such point. -/
theorem tube_profile_patch (hs : 3/2 < s) (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) (x : E) {f : XY → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ a, 3 < rad a → f a = 0) :
    LocalPatch hs 0 r x (fun _ p => f (tubeLabel ε Y p)) := by
  have hu (a : XY) (ha : 3 < rad a) : undo Y a = a := by
    have h : deform Y a = a := by simp [deform,hy.outside a ha]
    simpa only [h] using hy.small.left a
  have ho (p : Space) (hp : 3 < rad (sectionAt ε p)) : f (tubeLabel ε Y p) = 0 := by
    rw [tubeLabel,revolve_fixed he.1 (hu _ hp)]
    exact hz _ hp
  apply smooth_fixed_patch hs (by linarith)
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases h : 3 < rad (sectionAt ε p)
    · have hc : Continuous (sectionAt ε) := by unfold sectionAt cylR; fun_prop
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(rad_cont.comp hc).continuousAt.eventually (lt_mem_nhds h)] with q hq
      exact ho q hq
    have hp := scaled_positive he (le_of_not_gt h)
    rw [section_radius he.1] at hp
    have hn : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by intro hz'; simp [cylR,hz'] at hp
    have hd : ContDiffAt ℝ ∞ (sectionAt ε) p := by
      unfold sectionAt cylR
      fun_prop (disch := exact hn)
    simp only [tubeLabel,← undo_section he hy]
    exact hf.contDiffAt.comp p (hy.inverse.contDiffAt.comp p hd)
  intro p hp
  exact ho p (lt_of_not_ge fun h => by linarith [fixedBox_radial_lt (section_box he h)])

theorem tube_velocity_cut (hs : 3/2 < s) (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) (x : E) :
    LocalPatch hs 0 r x (fun _ p => velocityCut (tubeLabel ε Y p)) := by
  apply tube_profile_patch hs hr he hy x
  · unfold velocityCut
    exact Real.smoothTransition.contDiff.comp (f := fun a : XY => 2-(a.1^2+a.2^2)) (by fun_prop)
  intro a ha
  apply velocityCut_zero
  by_contra! h
  exact ha.not_ge (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)

theorem tube_density (hs : 3/2 < s) (hr : 4 ≤ r) (he : ε ∈ Set.Ioc (0:ℝ) (1/24))
    (hy : BaselineChart Y) (x : E) :
    LocalPatch hs 0 r x (fun _ p => density (tubeLabel ε Y p)) :=
  tube_profile_patch hs hr he hy x Clock.density_smooth
    (fun a ha => normalizedWeight_spec.1.vacuum (rad a) (by linarith))

end Dust.Spectral.Spatial
