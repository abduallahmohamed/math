import Ring.DiskSolve
open Set Dust.Finite Dust.Bootstrap MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1800000

/-- On one common neighborhood, explicit C¹ maps to Hʳ plane coordinates
represent the two actual forces on the disk, for every supported real input. -/
theorem disk_c1 {r : ℝ} {n : ℕ} (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) :
    let ht : r-1 ≤ 2*n := by linarith
    let h : 1 < r := by linarith
    let G := recover hr hn ∘ responseFlat hr ht A
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ he : e ∈ Ioc (0:ℝ) (1/24),
      let F := recover hr hn ∘ responseRing hr ht A he
      ∀ x : ForceParam, ‖x.1‖ < η → ‖x.2‖ < A →
      ContDiffAt ℝ 1 F x ∧ ContDiffAt ℝ 1 G x ∧
      ∀ {u : XY → XY} {w : XY → ℝ}, ShapeRep hr u x.1 → Represents hr x.2 w →
      Function.support w ⊆ closedRegion (3/2) →
      RealDiskAgrees h (F x) u w (radialPart e 1 0) (radialPart e 0 1) ∧
      RealDiskAgrees h (G x) u w (flatPart 1 0) (flatPart 0 1) := by
  intro ht h G
  obtain ⟨a,ha,hA⟩ := response_both hr ht A
  obtain ⟨b,hb,hB⟩ := stable_region hr n
  obtain ⟨c,hc,hC⟩ := disk_inside hr
  obtain ⟨d,hd,hD⟩ := weak_identity hr A (by norm_num : (1:ℝ)^2+0^2 ≤ 1)
  obtain ⟨f,hf,hF⟩ := weak_identity hr A (by norm_num : (0:ℝ)^2+1^2 ≤ 1)
  obtain ⟨g,hg,hG⟩ := small_cost n
  obtain ⟨t,hτ,hT⟩ := trim_small hr hg
  refine ⟨min a (min b (min c (min d (min f t)))),by positivity,?_⟩
  filter_upwards [hA,hD,hF,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0:ℝ) < min b (min g (1/24)) by positivity))] with e h₁ h₂ h₃ he0 h₄
  have he : 0 < e := he0
  obtain ⟨eb,eg,el⟩ := show e < b ∧ e < g ∧ e < 1/24 by simpa only [lt_min_iff] using h₄
  have hi : e ∈ Ioc (0:ℝ) (1/24) := ⟨he,el.le⟩
  refine ⟨hi,?_⟩
  intro F x hx hw
  simp only [lt_min_iff] at hx
  obtain ⟨xa,xb,xc,xd,xf,xt⟩ := hx
  obtain ⟨hR,hL⟩ := h₁ hi x xa hw
  have sr := hB x xb e he.le eb
  have sl := hB x xb 0 le_rfl hb
  refine ⟨solve_c1 hr hn hR sr,solve_c1 hr hn hL sl,?_⟩
  intro u w hu hv hs
  obtain ⟨_,_,k,hk,hK⟩ := hT hu xt (Subset.rfl : closedRegion (3/2) ⊆ _)
  obtain ⟨rx,lx⟩ := h₂ x xd hw hu hv
  obtain ⟨ry,ly⟩ := h₃ x xf hw hu hv
  have hm : IntegrableOn w (closedRegion (3/2)) :=
    hv.continuous.continuousOn.integrableOn_compact (compact_closedRegion _)
  have hflux := fun ψ (hψ : ContDiff ℝ 1 ψ) =>
    signed_flux hK (measurableSet_closedRegion _) hv.continuous.measurable hm he el.le hψ
  constructor
  · exact solve_disk hn ht (radialGood 1 0 hi) (radialGood 0 1 hi)
      (F := weakRing hr A 1 0 e) (G := weakRing hr A 0 1 e) hK hu hv hs (hC x xc)
      he.le el.le sr (hG k e k.coe_nonneg hk he.le eg) rx ry (fun ψ hψ => (hflux ψ hψ).1)
  · apply solve_disk hn ht (flatGood 1 0) (flatGood 0 1)
      (F := weakFlat hr A 1 0) (G := weakFlat hr A 0 1) hK hu hv hs (hC x xc)
      le_rfl (by norm_num) sl (hG k 0 k.coe_nonneg hk le_rfl hg) lx ly
    intro ψ hψ
    have ex : flatPart 1 0 = fun _ => flatX := by funext p x z; simp [flatPart,flatX]
    have ez : flatPart 0 1 = fun _ => flatZ := by funext p x z; simp [flatPart,flatZ]
    rw [ex,ez]
    exact (hflux ψ hψ).2
end Dust.Spectral
