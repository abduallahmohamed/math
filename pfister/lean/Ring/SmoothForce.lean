import Ring.DivDisk
open scoped ContDiff
open Set Dust.Finite Dust.Bootstrap MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1800000

/-- On one common neighborhood, explicit smooth maps to Hʳ plane coordinates
represent the two actual forces on the disk, for every supported real input. -/
theorem disk_smooth_force {r : ℝ} {n : ℕ} (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) :
    let ht : r-1 ≤ 2*n := by linarith
    let h : 1 < r := by linarith
    ∃ B : Op, let G := divDisk hr ht B 0 (flatGood 1 0) (flatGood 0 1)
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ he : e ∈ Ioc (0:ℝ) (1/24),
      let F := divDisk hr ht B e (radialGood 1 0 he) (radialGood 0 1 he)
      ∀ x : ForceParam, ‖x.1‖ < η → ‖x.2‖ < A →
      ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ G x ∧
      ∀ {u : XY → XY} {w : XY → ℝ}, ShapeRep hr u x.1 → Represents hr x.2 w →
      Function.support w ⊆ closedRegion (3/2) →
      F x = recover hr hn (responseRing hr ht A he x) ∧
      G x = recover hr hn (responseFlat hr ht A x) ∧
      RealDiskAgrees h (F x) u w (radialPart e 1 0) (radialPart e 0 1) ∧
      RealDiskAgrees h (G x) u w (flatPart 1 0) (flatPart 0 1) := by
  intro ht h
  obtain ⟨B,hB'⟩ := div_local h hn
  refine ⟨B,?_⟩
  intro G
  obtain ⟨a,ha,hA⟩ := div_region hr B
  obtain ⟨l,hl,hL⟩ := disk_c1 hr hn A
  obtain ⟨b,hb,hB⟩ := stable_region hr n
  obtain ⟨c,hc,hC⟩ := disk_inside hr
  obtain ⟨d,hd,hD⟩ := weak_identity hr A (by norm_num : (1:ℝ)^2+0^2 ≤ 1)
  obtain ⟨f,hf,hF⟩ := weak_identity hr A (by norm_num : (0:ℝ)^2+1^2 ≤ 1)
  obtain ⟨g,hg,hG⟩ := small_cost n
  obtain ⟨t,hτ,hT⟩ := trim_small hr hg
  refine ⟨min l (min a (min b (min c (min d (min f t))))),by positivity,?_⟩
  filter_upwards [hL,hD,hF,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0:ℝ) < min a (min b (min g (1/24))) by positivity))] with e h₁ h₂ h₃ he0 h₄
  have he : 0 < e := he0
  obtain ⟨ea,eb,eg,el⟩ := show e < a ∧ e < b ∧ e < g ∧ e < 1/24 by simpa only [lt_min_iff] using h₄
  have hi : e ∈ Ioc (0:ℝ) (1/24) := ⟨he,el.le⟩
  refine ⟨hi,?_⟩
  intro F x hx hw
  simp only [lt_min_iff] at hx
  obtain ⟨xl,xa,xb,xc,xd,xf,xt⟩ := hx
  obtain ⟨hi',hC1⟩ := h₁
  have sr := hB x xb e he.le eb
  have sl := hB x xb 0 le_rfl hb
  have ar := hA x xa e he.le ea
  have al := hA x xa 0 le_rfl ha
  refine ⟨div_disk_smooth hr ht B e _ _ (hC x xc) sr.1 ar,
    div_disk_smooth hr ht B 0 _ _ (hC x xc) sl.1 al,?_⟩
  intro u w hu hv hs
  obtain ⟨_,_,k,hk,hK⟩ := hT hu xt (Subset.rfl : closedRegion (3/2) ⊆ _)
  obtain ⟨rx,lx⟩ := h₂ x xd hw hu hv
  obtain ⟨ry,ly⟩ := h₃ x xf hw hu hv
  have hm : IntegrableOn w (closedRegion (3/2)) :=
    hv.continuous.continuousOn.integrableOn_compact (compact_closedRegion _)
  have hflux := fun ψ (hψ : ContDiff ℝ 1 ψ) =>
    signed_flux hK (measurableSet_closedRegion _) hv.continuous.measurable hm he el.le hψ
  have er : F x = recover hr hn (responseRing hr ht A hi x) :=
    div_disk_eq hB' hn ht (radialGood 1 0 hi) (radialGood 0 1 hi)
      (F := weakRing hr A 1 0 e) (G := weakRing hr A 0 1 e) hK hu hv hs (hC x xc)
      he.le el.le sr (hG k e k.coe_nonneg hk he.le eg) rx ry (fun ψ hψ => (hflux ψ hψ).1) ar
  have exl : G x = recover hr hn (responseFlat hr ht A x) := by
    refine div_disk_eq hB' hn ht (flatGood 1 0) (flatGood 0 1)
      (F := weakFlat hr A 1 0) (G := weakFlat hr A 0 1) hK hu hv hs (hC x xc)
      le_rfl (by norm_num) sl (hG k 0 k.coe_nonneg hk le_rfl hg) lx ly ?_ al
    intro ψ hψ
    have ex : flatPart 1 0 = fun _ => flatX := by funext p x z; simp [flatPart,flatX]
    have ez : flatPart 0 1 = fun _ => flatZ := by funext p x z; simp [flatPart,flatZ]
    rw [ex,ez]
    exact (hflux ψ hψ).2
  refine ⟨er,exl,?_⟩
  rw [er,exl]
  exact (hC1 x xl hw).2.2 hu hv hs
end Dust.Spectral
