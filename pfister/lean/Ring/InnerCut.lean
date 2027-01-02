import Ring.HReciprocal
import Ring.VacuumDifference

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 700000
variable {r : ℝ}

theorem inner_cut (hr : 0 < r) : ∃ χ : ShiftCut r, ∀ x, 1 ≤ radial x → χ.val x = 0 := by
  let a := min r 1 / 2
  obtain ⟨χ,h,h'⟩ := ball_cut (show 0 < a by unfold a; positivity)
  have h₁ : 2*a ≤ r := by unfold a; linarith [min_le_left r 1]
  have h₂ : 2*a ≤ 1 := by unfold a; linarith [min_le_right r 1]
  exact ⟨⟨χ.val,χ.smooth,h 0 (by simp [radial,radiusSq,Dust.xy]; unfold a; positivity),
    fun x hx => h' x (h₁.trans (hx.trans (space_norm_le_radial x))),
    fun x hx => h' x (by linarith)⟩,fun x hx => h' x (h₂.trans hx)⟩

theorem inner_cut_coeff : ∃ c : Coeff, (∀ x, radial x ≤ 1 → hRead x (hPure c) = 1) ∧
    (∀ x, 2 ≤ radial x → hRead x (hPure c) = 0) := by
  obtain ⟨χ,h,h'⟩ := ball_cut (show (0:ℝ) < 1 by norm_num)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  obtain ⟨c,hc⟩ := smooth_coord (show 3/2 < (2:ℝ) by norm_num)
    (Complex.ofRealCLM.contDiff.comp (χ.smooth.comp L.contDiff))
    ((χ.compact.comp_homeomorph L.toHomeomorph).comp_left rfl)
  have he (x : Space) : hRead x (hPure c) = (χ.val x : ℂ) := by
    rw [hRead_pure,hc]
    rfl
  exact ⟨c, fun x hx => by rw [he,h x hx,Complex.ofReal_one],
    fun x hx => by rw [he,h' x (by simpa using hx),Complex.ofReal_zero]⟩

private theorem inner_derivatives {χ : ShiftCut r} {x : Space} {f g : Space → ℝ}
    (hχ : χ.val =ᶠ[𝓝 x] fun _ => 0) (hf : f =ᶠ[𝓝 x] g) (w : Space) (d : Index) :
    (partialD d f =ᶠ[𝓝 x] partialD d g) ∧ (shiftPartial χ w d f =ᶠ[𝓝 x] partialD d g) := by
  constructor
  · filter_upwards [hf.fderiv (𝕜:=ℝ)] with y hy
    simp only [partialD,hy]
  · filter_upwards [hf.fderiv (𝕜:=ℝ),hχ.fderiv (𝕜:=ℝ)] with y hy hz
    simp [shiftPartial,shiftDir,partialD,hy,hz]

theorem vacuum_diff_outer {χ : ShiftCut r} (hχ : ∀ x, 1 ≤ radial x → χ.val x = 0)
    (δ : ℝ) (w p : Space) (ρ : ℝ) (H : Metric) (t x : Space) (hx : 1 < radial x)
    (i j : Index) :
    vacuumDiff χ δ w (zoom p ρ H) (shiftMetric χ p ρ H t) x i j = 0 := by
  let G := zoom p ρ H
  let F := G + shiftMetric χ p ρ H t
  have hz : χ.val =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [radial_cont.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hχ y hy.le
  have he : F =ᶠ[𝓝 x] G := by
    filter_upwards [hz] with y hy
    ext a b
    simp [F,shiftMetric,shiftDiff,hy]
  have hf (a b : Index) : (fun z => F z a b) =ᶠ[𝓝 x] (fun z => G z a b) := by
    filter_upwards [he] with y hy
    rw [hy]
  have ht (I : Tensor) : metricTraceD2 F I i j x = metricTraceD2 G I i j x := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(inner_derivatives hz (inner_derivatives hz (hf i j) w l).1 w a).1.self_of_nhds]
  have hs (I : Tensor) : shiftTrace χ w F I i j x = metricTraceD2 G I i j x := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(inner_derivatives hz (inner_derivatives hz (hf i j) w l).2 w a).2.self_of_nhds]
  have hq (I : Tensor) : quadRic (shiftJetField χ w F x) I i j 0 = quadRic G I i j x := by
    have hd (d a b : Index) :
        partialD d (fun z => shiftJetField χ w F x z a b) 0 =
          1 * partialD d (fun z => G z a b) x := by
      rw [shift_jet_eq,one_mul]
      exact (inner_derivatives hz (hf a b) w d).2.self_of_nhds
    simpa using quad_transport hd I i j
  have hm : trialMetric δ F x = trialMetric δ G x := by simp only [trialMetric,he.self_of_nhds]
  change shiftRhs χ w δ F 0 x i j - zoomRhs δ G 0 x i j = 0
  simp only [shiftRhs,zoomRhs,hm,hs,hq]
  rw [ht Dust.flat,sub_self]

end Dust.Spectral.Spatial
