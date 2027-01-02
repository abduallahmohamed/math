import Ring.ResponseLimit
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1200000

def LocalJetLimit (f : ThinIndex → ForceParam → Pair) (g : ForceParam → Pair)
    (x : ForceParam) :=
  ∃ s ∈ 𝓝 x, ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[>] (0:ℝ),
    ∀ he : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ s,
    ‖f ⟨e,he⟩ y - g y‖ < δ ∧ ‖fderiv ℝ (f ⟨e,he⟩) y - fderiv ℝ g y‖ < δ

theorem disk_limit {r A : ℝ} {n : ℕ} (hr : 1 < r-1) (hn : r ≤ 2*n) (hA : 0 < A) :
    let ht : r-1 ≤ 2*n := by linarith
    ∃ η : ℝ, 0 < η ∧ ∀ x : ForceParam, ‖x.1‖ < η → ‖x.2‖ < A →
      LocalJetLimit (fun e => recover hr hn ∘ responseRing hr ht A e.property)
        (recover hr hn ∘ responseFlat hr ht A) x := by
  intro ht
  obtain ⟨a,ha,h⟩ := response_limit hr ht hA.le
  obtain ⟨b,hb,hb'⟩ := stable_region hr n
  obtain ⟨c,hc,hc'⟩ := response_both hr ht A
  refine ⟨min a (min b c),by positivity,?_⟩
  intro x hx hw
  simp only [lt_min_iff] at hx
  have hs := hb' x hx.2.1 0 le_rfl hb
  have hk := recover_smooth hn (responseFlat hr ht A x) hs.1 hs.2
  have hf : ContDiffAt ℝ 1 (responseFlat hr ht A) x := by
    obtain ⟨e,he,h₁,h₂⟩ := (hc'.and ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))))).exists
    exact (he ⟨h₁,h₂.le⟩ x hx.2.2 hw).2
  obtain ⟨s,hs,ρ,hρ,C,hC,hL⟩ := jet_near hf hk
  have hU : ∀ᶠ y in 𝓝 x, y ∈ s ∧ ‖y.1‖ < a ∧ ‖y.2‖ < A :=
    (eventually_mem_set.mpr hs).and
      ((continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hx.1)).and
        (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hw)))
  refine ⟨_,hU,?_⟩
  intro δ hd
  let ε := min (ρ/2) (δ/(2*C))
  have hε : 0 < ε := by unfold ε; positivity
  have hb₁ : ε < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hb₂ : C * ε < δ := by
    have ht' : ε * (2*C) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  filter_upwards [h ε hε] with e he
  intro hi y hy
  obtain ⟨hy,h₁,h₂⟩ := hy
  have hu := he hi y h₁ h₂
  have hv : ‖firstJet (responseRing hr ht A hi) y - firstJet (responseFlat hr ht A) y‖ ≤ ε :=
    (Prod.norm_def _).trans_le (max_le hu.2.2.1 hu.2.2.2)
  have hv' := (hL y hy _ hu.1 (hv.trans_lt hb₁)).trans_lt
    ((mul_le_mul_of_nonneg_left hv hC.le).trans_lt hb₂)
  rw [Prod.norm_def,max_lt_iff] at hv'
  exact hv'
end Dust.Spectral
