import Ring.ShiftWindow
noncomputable section
open Filter Topology Set
namespace Dust.Spectral.Spatial
variable {r : ℝ}
set_option maxHeartbeats 750000

theorem vacuum_window (χ : ShiftCut r) {M : Metric} {p : Space}
    (hm : ∀ᶠ z in 𝓝 p, M z = 0) :
    ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ᶠ w in 𝓝 (0:Space),
      (ρ^2 • zoom p ρ M) ∘ shiftPoint χ w = ρ^2 • zoom p ρ M := by
  let S := {z : (ℝ × Space) × Space | M (p + z.1.1 • shiftPoint χ z.1.2 z.2) = 0 ∧
    M (p + z.1.1 • z.2) = 0}
  have hc := χ.hd.continuous
  have ht : ({0} : Set (ℝ × Space)) ×ˢ Metric.closedBall (0:Space) 2 ⊆ interior S := by
    rintro ⟨u,x⟩ ⟨hu,_⟩
    change u = 0 at hu
    subst u
    apply mem_interior_iff_mem_nhds.mpr
    have ha : Continuous (fun z : (ℝ × Space) × Space =>
        p + z.1.1 • shiftPoint χ z.1.2 z.2) := by unfold shiftPoint; fun_prop
    have hb : Continuous (fun z : (ℝ × Space) × Space => p + z.1.1 • z.2) := by fun_prop
    have hx := ha.tendsto (0,x)
    have hy := hb.tendsto (0,x)
    simp only [Prod.fst_zero,zero_smul,add_zero] at hx hy
    exact (hx.eventually hm).and (hy.eventually hm)
  obtain ⟨U,V,hU,_,h₀,hV,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior ht
  have hn : U ∈ 𝓝 ((0:ℝ),(0:Space)) := hU.mem_nhds (h₀ (mem_singleton _))
  rw [nhds_prod_eq] at hn
  obtain ⟨A,hA,B,hB,hab⟩ := Filter.mem_prod_iff.mp hn
  filter_upwards [hA] with ρ hρ
  filter_upwards [hB] with w hw
  funext x
  by_cases hx : radial x ≤ 2
  · have hball : x ∈ Metric.closedBall (0:Space) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (space_norm_le_radial x).trans hx
    obtain ⟨h₁,h₂⟩ := (show ((ρ,w),x) ∈ S from interior_subset
      (h ⟨hab (Set.mk_mem_prod hρ hw),hV hball⟩))
    change ρ^2 • M (p + ρ • shiftPoint χ w x) = ρ^2 • M (p + ρ • x)
    exact congrArg (fun b : Tensor => ρ^2 • b) (h₁.trans h₂.symm)
  simp [shiftPoint,χ.outer x (le_of_not_ge hx)]

end Dust.Spectral.Spatial
