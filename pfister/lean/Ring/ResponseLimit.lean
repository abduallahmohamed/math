import Ring.JetProduct
open Dust.Finite Set Filter Topology
noncomputable section
namespace Dust.Spectral
variable {r a b A : ℝ} {n : ℕ}
set_option maxHeartbeats 1100000
lemma jet_band (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (hu : a^2+b^2 ≤ 1) (hA : 0 ≤ A) :
    JetClose A (fun e => diskBand hr hn (radialGood a b e.property))
      (diskBand hr hn (flatGood a b)) := by
  obtain ⟨ρ,hρ,hp⟩ := disk_inside hr
  obtain ⟨η,hη,h⟩ := diskBand_uniform hu hA hr hn
  refine ⟨min ρ η,lt_min hρ hη,?_⟩
  intro δ hd
  filter_upwards [h δ hd] with e he
  intro hi x hx hw
  have hs := hp x (lt_min_iff.mp hx).1
  obtain ⟨hf,hg⟩ := he hi x (lt_min_iff.mp hx).2 hw.le
  exact ⟨(diskBand_smooth hr hn _ hs).differentiableAt (by simp),
    (diskBand_smooth hr hn _ hs).differentiableAt (by simp),hf.le,hg.le⟩

lemma jet_weak (hr : 1 < r-1) (A : ℝ) (hu : a^2+b^2 ≤ 1) :
    JetClose A (fun e => weakRing hr A a b e.val) (weakFlat hr A a b) := by
  obtain ⟨η,hη,hp⟩ := weakDomain_inside hr A
  obtain ⟨hc,hf,hg,hk⟩ := weak_c1 hr A hu
  refine ⟨η,hη,?_⟩
  intro δ hd
  filter_upwards [hc,Metric.tendstoUniformlyOn_iff.mp hg δ hd,
    Metric.tendstoUniformlyOn_iff.mp hk δ hd] with e he hv hw
  intro _ x hx ha
  have hs := hp x hx ha
  have ho : weakDomain hr A ∈ 𝓝 x := isOpen_interior.mem_nhds hs
  refine ⟨(he.contDiffAt ho).differentiableAt one_ne_zero,
    (hf.contDiffAt ho).differentiableAt one_ne_zero,?_,?_⟩
  · rw [← dist_eq_norm,dist_comm]; exact (hv x hs).le
  rw [← dist_eq_norm,dist_comm]; exact (hw x hs).le

theorem response_limit (hr : 1 < r-1) (hn : r-1 ≤ 2*n) (hA : 0 ≤ A) :
    JetClose A (fun e => responseRing hr hn A e.property) (responseFlat hr hn A) := by
  have hx : (1:ℝ)^2+0^2 ≤ 1 := by norm_num
  have hy : (0:ℝ)^2+1^2 ≤ 1 := by norm_num
  have hv : Differentiable ℝ (fun p : ForceParam => trimOp (show 1 < r by linarith) p.1) :=
    (trimOp _).differentiable.comp differentiable_fst
  have hw : Differentiable ℝ (fun p : ForceParam => p.2) := differentiable_snd
  exact (((jet_thickness A).pair (jet_same A hv)).pair ((jet_same A hw).pair
    ((jet_band hr hn hx hA).pair (jet_band hr hn hy hA)))).pair
      ((jet_weak hr A hx).pair (jet_weak hr A hy))
end Dust.Spectral
