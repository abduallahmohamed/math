import Ring.WeakFamily
open Set Metric Dust.Finite MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1000000
variable {r : ℝ} (hr : 1 < r-1) (A : ℝ)

def weakDomain := interior (thinDomain (zeroBase hr A) (weakFamily hr A) 3)
def weakRing (a b e : ℝ) := weakCut ∘ ringField (zeroBase hr A) (weakFamily hr A) a b e
def weakFlat (a b : ℝ) := weakCut ∘ flatField (zeroBase hr A) (weakFamily hr A) a b

lemma base_bound : ∀ p ∈ ball 0 3, ‖(zeroBase hr A).X p‖ ≤ 3 :=
  fun _ hp => (mem_ball_zero_iff.mp hp).le

lemma weakDomain_inside :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ForceParam, ‖x.1‖ < η → ‖x.2‖ < A → x ∈ weakDomain hr A := by
  have h0 := thinDomain_nhds (zeroBase hr A) (weakFamily hr A) 3
    (by norm_num) (motion_spec hr).1 (cap_nonneg hr A) (base_bound hr A)
    (fun x hx => ((motion_spec hr).2 x hx).1)
  obtain ⟨η,hη,h⟩ := Metric.mem_nhds_iff.mp h0
  let s : Set ForceParam := {x | ‖x.1‖ < η ∧ ‖x.2‖ < A}
  have hs : IsOpen s := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hi : s ⊆ thinDomain (zeroBase hr A) (weakFamily hr A) 3 := by
    intro x hx
    have hz := h (show (x.1,(0:Coeff)) ∈ ball (0:ForceParam) η by
      rw [mem_ball,dist_zero_right,Prod.norm_def]; exact max_lt hx.1 (by simpa using hη))
    refine ⟨hz.1,fun p _ => ?_,hz.2.2⟩
    change ‖(0:ℝ) + weightStep hr x p‖ ≤ _
    rw [zero_add]
    exact (weight_le hr A x (hx.2.le.trans (le_max_right _ _)) p).trans
      (le_add_of_nonneg_right (cap_nonneg hr A))
  exact ⟨η,hη,fun _ hx hw => interior_maximal hi hs ⟨hx,hw⟩⟩

theorem weak_c1 {a b : ℝ} (hu : a^2+b^2 ≤ 1) :
    (∀ᶠ e in 𝓝[>] (0:ℝ), ContDiffOn ℝ 1 (weakRing hr A a b e) (weakDomain hr A)) ∧
    ContDiffOn ℝ 1 (weakFlat hr A a b) (weakDomain hr A) ∧
    TendstoUniformlyOn (weakRing hr A a b) (weakFlat hr A a b) (𝓝[>] 0) (weakDomain hr A) ∧
    TendstoUniformlyOn (fun e => fderiv ℝ (weakRing hr A a b e))
      (fderiv ℝ (weakFlat hr A a b)) (𝓝[>] 0) (weakDomain hr A) := by
  obtain ⟨_,hc,hf,hv,hd,_⟩ := thin_c1 (zeroBase hr A) (weakFamily hr A) 3 hu
    (by norm_num) (motion_spec hr).1 (cap_nonneg hr A) (base_bound hr A)
    (fun x hx => ((motion_spec hr).2 x hx).1)
  exact ⟨hc.mono fun _ he => weakCut_c1 he,weakCut_c1 hf,
    weak_transfer (hc.mono fun _ he x hx =>
      (he.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx => (hf.contDiffAt (isOpen_interior.mem_nhds hx)).differentiableAt one_ne_zero) hv hd⟩
end Dust.Spectral
