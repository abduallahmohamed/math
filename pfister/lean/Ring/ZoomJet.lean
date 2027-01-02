import Ring.ScaleLimit
import Ring.ZoomSource
noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

abbrev ZoomJet := Coeff × (Index → Coeff) × (Index → Index → Coeff)

def MatchesZoom (κ : Space → ℝ) (p : Space) (ρ : ℝ) (g : Space → ℝ) (A : ZoomJet) :=
  let G := fun x => g (p + ρ • x)
  LocalRep 2 A.1 (fun x => κ x * (G x - g p)) ∧
  (∀ i, LocalRep 2 (A.2.1 i) (fun x => κ x * partialD i G x)) ∧
  ∀ i j, LocalRep 2 (A.2.2 i j) (fun x => κ x * partialD i (partialD j G) x)

theorem zoom_jet {κ : Space → ℝ} (hc : ContDiff ℝ 2 κ)
    (ho : ∀ x, 4 ≤ radial x → κ x = 0)
    (p : Space) {g : Space → ℝ} (hg : ContDiff ℝ 4 g) :
    ∃ A : ℝ → ZoomJet, Tendsto A (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝 0, MatchesZoom κ p ρ g (A ρ) := by
  have h2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have h3 (i : Index) : ContDiff ℝ 3 (partialD i g) :=
    (hg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have h4 (i j : Index) : ContDiff ℝ 2 (partialD i (partialD j g)) :=
    ((h3 j).fderiv_right (by norm_num)).clm_apply contDiff_const
  obtain ⟨a,ta,ha⟩ := scale_jet hc ho p h2 (contDiff_const (c:=(1:ℝ)))
  choose b tb hb using fun i =>
    scale_jet hc ho p ((h3 i).of_le (by norm_num)) (contDiff_id (E:=ℝ))
  choose c tc hh using fun i j =>
    scale_jet hc ho p (h4 i j) (show ContDiff ℝ 2 (fun t : ℝ => t^2) by fun_prop)
  have tb' : Tendsto (fun t i => b i t) (𝓝 0) (𝓝 0) := tendsto_pi_nhds.mpr tb
  have tc' : Tendsto (fun t i j => c i j t) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (tc i)
  refine ⟨fun t => (a t,fun i => b i t,fun i j => c i j t),
    ta.prodMk_nhds (tb'.prodMk_nhds tc'),?_⟩
  filter_upwards [ha,eventually_all.mpr hb,
    eventually_all.mpr fun i => eventually_all.mpr (hh i)] with t h₀ h₁ h₂
  refine ⟨by simpa using h₀,?_,?_⟩
  · intro i
    simpa only [id_eq,zero_mul,sub_zero,zoom_partial p t h2] using h₁ i
  · intro i j
    simpa only [zero_pow (by norm_num : 2 ≠ 0),zero_mul,sub_zero,zoom_second p t h2] using h₂ i j

end Dust.Spectral.Spatial
