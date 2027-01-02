import Ring.SourceChange
import Ring.ShiftCut
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 650000

theorem scale_limit {F : ℝ → Space → ℝ}
    (hd : ContDiff ℝ 2 (Function.uncurry F))
    (hz : F 0 = 0) (ho : ∀ t x, 4 ≤ radial x → F t x = 0) :
    ∃ z : ℝ → Coeff, Tendsto z (𝓝 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝 0, LocalRep 2 (z t) (F t) := by
  obtain ⟨A,hA,he⟩ := small_change (fun _ => hd.contDiffAt) hz (Eventually.of_forall ho)
  let z := fun y => (A y).val.1.val.2
  have H := tendsto_subtype_rng.mp hA
  have J := tendsto_subtype_rng.mp H.fst_nhds
  refine ⟨z,J.snd_nhds,?_⟩
  filter_upwards [he] with t ht
  rw [← ht]
  have hs : (3:ℝ)/2 < 3-1 := by norm_num
  have hv : LocalRep (3-1) (z t) (sourceField (amplitude _ _ (A t))) :=
    rep_embed hs (source_rep hs (A t).val.1)
  norm_num at hv
  exact hv

theorem scale_jet {χ : Space → ℝ} (hc : ContDiff ℝ 2 χ)
    (ho : ∀ x, 4 ≤ radial x → χ x = 0)
    (p : Space) {g : Space → ℝ} (hg : ContDiff ℝ 2 g)
    {b : ℝ → ℝ} (hb : ContDiff ℝ 2 b) :
    ∃ z : ℝ → Coeff, Tendsto z (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝 0, LocalRep 2 (z ρ)
        (fun x => χ x * (b ρ * g (p + ρ • x) - b 0 * g p)) := by
  apply scale_limit
  · unfold Function.uncurry
    fun_prop
  · funext x
    simp
  · intro t x hx
    simp [ho x hx]

end Dust.Spectral.Spatial
