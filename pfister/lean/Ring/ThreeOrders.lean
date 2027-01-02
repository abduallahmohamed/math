import Ring.CommonBranch
noncomputable section
open Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- One order-six state solves all three equations at a common positive thickness.
All orders use the same auxiliary parametrix index three. -/
theorem three_orders :
    let h₆ : 1 < ((6:ℕ):ℝ) := by norm_num
    let h₅ : 1 < ((5:ℕ):ℝ) := by norm_num
    let h₄ : 1 < ((4:ℕ):ℝ) := by norm_num
    let b₆ : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    let b₅ : 1 < ((5:ℕ):ℝ)-1 := by norm_num
    let b₄ : 1 < ((4:ℕ):ℝ)-1 := by norm_num
    ∀ u ∈ 𝓝 (0 : motionGraph h₆ × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ u,
        RegularRoot (n:=3) b₆ (by norm_num) ⟨e,he⟩ z ∧
        RegularRoot (n:=3) b₅ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₅ (by norm_num) z) ∧
        RegularRoot (n:=3) b₄ (by norm_num) ⟨e,he⟩ (lowerState h₆ h₄ (by norm_num) z) := by
  intro h₆ h₅ h₄ b₆ b₅ b₄ u hu
  have hn : ((6:ℕ):ℝ) ≤ 2*((3:ℕ):ℝ) := by norm_num
  obtain ⟨t,ht,ht'⟩ := root_near 6 (by decide) hn
  obtain ⟨v,hv,hv'⟩ := root_lower_near 6 5 (by decide) (by decide) hn
  obtain ⟨w,hw,hw'⟩ := root_lower_near 6 4 (by decide) (by decide) hn
  obtain ⟨r,_,hr,hsol⟩ := thin_branch 6 (by decide) hn (u ∩ t ∩ v ∩ w)
    (inter_mem (inter_mem (inter_mem hu ht) hv) hw)
  filter_upwards [ht',hv',hw',hsol,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))]
    with e et ev ew ef ep eq
  have hi : e ∈ Ioc (0:ℝ) (1/24) := ⟨ep,le_of_lt eq⟩
  obtain ⟨z,hz,hz'⟩ := (ef hi).1.exists
  obtain ⟨⟨⟨zu,zt⟩,zv⟩,zw⟩ := hr hz
  exact ⟨hi,z,zu,et hi z zt hz',ev hi z zv hz',ew hi z zw hz'⟩

end Dust.Spectral
