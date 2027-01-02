import Ring.RevolveChart
import Ring.TrialMatter
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral

def spatialDensity (ε : ℝ) (Q : Space → Space) (ρ : XY → ℝ) (x : Space) :=
  ρ (sectionAt ε (Q x))

lemma section_smooth {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {ρ : XY → ℝ}
    (hs : ContDiff ℝ ∞ ρ) (hv : ∀ a, 1 ≤ rad a → ρ a = 0) :
    ContDiff ℝ ∞ (ρ ∘ sectionAt ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : 3 < rad (sectionAt ε x)
  · have hc : Continuous (sectionAt ε) := by unfold sectionAt cylR; fun_prop
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(rad_cont.comp hc).continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact hv _ (le_trans (by norm_num : (1:ℝ) ≤ 3) hy.le)
  have hr := scaled_positive he (le_of_not_gt h)
  rw [section_radius he.1] at hr
  have hn : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by intro hz; simp [cylR,hz] at hr
  apply hs.contDiffAt.comp x
  unfold sectionAt cylR
  fun_prop (disch := exact hn)

structure SpatialMatter (ε : ℝ) (F : XY → XY) (ρ : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  sign : ∀ x, 0 ≤ ρ x
  vacuum : ∀ x ∉ fixedBox, ρ x = 0
  axial : ∀ θ x, ρ (spin θ x) = ρ x
  interior : ∀ x, 0 < ρ x ↔ ∃ a θ, rad a < 1 ∧
    cylinder ![1 + ε * (F a).1, ε * (F a).2] θ = x

theorem spatial_matter {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {F G : XY → XY}
    (hc : SpatialChart (revolve ε F) (revolve ε G)) {ρ : XY → ℝ}
    (hs : ContDiff ℝ ∞ ρ) (hv : ∀ a, 1 ≤ rad a → ρ a = 0)
    (hp : {a | 0 < ρ a} = {a | rad a < 1}) :
    SpatialMatter ε F (spatialDensity ε (revolve ε G) ρ) := by
  have pos (a : XY) : 0 < ρ a ↔ rad a < 1 := Set.ext_iff.mp hp a
  refine ⟨(section_smooth he hs hv).comp hc.backward,?_,?_,?_,?_⟩
  · intro x
    unfold spatialDensity
    generalize sectionAt _ _ = a
    rcases lt_or_ge (rad a) 1 with ha|ha
    · exact ((pos a).mpr ha).le
    · exact (hv a ha).ge
  · intro x hx
    unfold spatialDensity
    rw [(hc.outside x hx).2]
    exact hv _ (le_of_not_gt fun ht => hx (section_box he (by linarith)))
  · intro θ x
    simp only [spatialDensity,revolve_spin,sectionAt_spin]
  intro x
  unfold spatialDensity
  rw [pos]
  constructor
  · intro ha
    obtain ⟨θ,hθ⟩ := section_cylinder he.1 (revolve ε G x)
    refine ⟨_,θ,ha,?_⟩
    rw [← revolve_cylinder he.1 F _ (scaled_positive he (by linarith)),hθ,hc.right x]
  rintro ⟨a,θ,ha,rfl⟩
  have hr := scaled_positive he (show rad a ≤ 3 by linarith)
  rw [← revolve_cylinder he.1 F a hr,hc.left _,sectionAt_cylinder he.1 a hr]
  exact ha
end Dust.Spectral
