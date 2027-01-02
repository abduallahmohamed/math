import Ring.PoissonRecover

noncomputable section
open Filter Topology Set
namespace Dust.Spectral.Spatial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Space → ℝ}

private theorem joint_partial {z : E × Space} (n : ℕ)
    (hd : ContDiffAt ℝ (↑(n+1 : ℕ)) (Function.uncurry f) z) (i : Index) :
    ContDiffAt ℝ n (Function.uncurry (fun y => partialD i (f y))) z := by
  let v := ContinuousLinearMap.inr ℝ E Space (spacePart (basis i))
  have hc := (hd.fderiv_right (m := n) (by simp)).clm_apply (contDiffAt_const (c := v))
  apply hc.congr_of_eventuallyEq
  filter_upwards [hd.eventually (by simp)] with p hp
  have h := (hp.differentiableAt (by simp)).hasFDerivAt.comp (f := fun q => (p.1,q)) p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  exact DFunLike.congr_fun h.fderiv (spacePart (basis i))

theorem joint_lap_four {z : E × Space}
    (hd : ContDiffAt ℝ 4 (Function.uncurry f) z) :
    ContDiffAt ℝ 2 (Function.uncurry (fun y => spaceLap (f y))) z := by
  change ContDiffAt ℝ 2 (fun p : E × Space => spaceLap (f p.1) p.2) z
  unfold spaceLap
  apply ContDiffAt.sum
  intro i _
  exact joint_partial 2 (joint_partial 3 hd i.succ) i.succ

private theorem joint_lap {z : E × Space}
    (hd : ContDiffAt ℝ 2 (Function.uncurry f) z) :
    ContinuousAt (fun p : E × Space => spaceLap (f p.1) p.2) z := by
  suffices h : ContDiffAt ℝ 0 (fun p : E × Space => spaceLap (f p.1) p.2) z from h.continuousAt
  unfold spaceLap
  apply ContDiffAt.sum
  intro i _
  exact joint_partial 0 (joint_partial 1 hd i.succ) i.succ

theorem lap_tube (hd : ∀ p, ContDiffAt ℝ 2 (Function.uncurry f) (x,p))
    (hz : f x = 0) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, ∀ p, radial p ≤ 8 → ContDiffAt ℝ 2 (f y) p ∧
      |f y p| ≤ η ∧ |spaceLap (f y) p| ≤ η := by
  let S := {z : E × Space | ContDiffAt ℝ 2 (f z.1) z.2 ∧
    |f z.1 z.2| ≤ η ∧ |spaceLap (f z.1) z.2| ≤ η}
  have ht : ({x} : Set E) ×ˢ Metric.closedBall (0 : Space) 8 ⊆ interior S := by
    rintro ⟨y,p⟩ ⟨hy,_⟩
    change y = x at hy
    subst y
    apply mem_interior_iff_mem_nhds.mpr
    have hf : |Function.uncurry f (x,p)| < η := by simpa [hz] using hη
    have hp0 (i : Index) : partialD i 0 = 0 := by funext q; simp [partialD]
    have hl : |spaceLap (f x) p| < η := by simpa [hz,spaceLap,hp0] using hη
    filter_upwards [(hd p).eventually (by norm_num),
      (hd p).continuousAt.abs.eventually (gt_mem_nhds hf),
      (joint_lap (hd p)).abs.eventually (gt_mem_nhds hl)] with z hd' hf' hl'
    exact ⟨hd'.comp (f := fun q => (z.1,q)) z.2 (contDiffAt_const.prodMk contDiffAt_id),
      hf'.le,hl'.le⟩
  obtain ⟨U,V,hU,_,hx,hV,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior ht
  filter_upwards [hU.mem_nhds (hx (mem_singleton x))] with y hy
  intro p hp
  have hb : p ∈ Metric.closedBall (0 : Space) 8 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (space_norm_le_radial p).trans hp
  exact interior_subset (@h (y,p) ⟨hy,hV hb⟩)

end Dust.Spectral.Spatial
