import Ring.OrbitKick
import Ring.StateFamily

noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 4096

theorem kick_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {K : E × XY → XY → XY} {s : ℝ} {k : 1 < s} (ha : 1 < s-2)
    (h1 : DiskFamily k (x,(0:XY)) (fun q p => (K q p).1))
    (h2 : DiskFamily k (x,(0:XY)) (fun q p => (K q p).2))
    (h0 : ∀ v p, p ∈ closedRegion 2 → K (x,v) p = K (x,0) p) (c : CollarKey) :
    Tendsto (fun q : E × CollarKey => fderiv ℝ (fun v => K (q.1,v) (arcLabel q.2)) (0:XY))
      (𝓝 (x,c)) (𝓝 0) := by
  obtain ⟨A,ha₁,hA⟩ := h1
  obtain ⟨B,ha₂,hB⟩ := h2
  let H := fun z : (E × XY) × XY => vectorValue k (A (z.1.1,z.2),B (z.1.1,z.2)) z.1.2
  let P := fun q : E × CollarKey => ((q.1,arcLabel q.2),(0:XY))
  have hp : Continuous P := (continuous_fst.prodMk (arc_label_cont.comp continuous_snd)).prodMk
    continuous_const
  have hd : ContDiffAt ℝ 1 H (P (x,c)) := by
    have hu : ContDiffAt ℝ 1 (fun z : (E × XY) × XY => (z.1.1,z.2)) (P (x,c)) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    let F := fun z : (E × XY) × XY => (z.1.1,z.2)
    have hw : ContDiffAt ℝ 1 (fun y => (A y,B y)) (F (P (x,c))) :=
      (ha₁.prodMk ha₂).of_le (by simp)
    have hb := hw.comp (P (x,c)) (f := F) hu
    have hr : ContDiffAt ℝ 1 (fun z : (E × XY) × XY => z.1.2) (P (x,c)) :=
      contDiffAt_fst.snd
    have hdisk := hb.prodMk hr
    have hg := (arc_eval k ha).contDiffAt.comp (P (x,c)) hdisk
    exact hg
  let I := ContinuousLinearMap.inr ℝ (E × XY) XY
  let D := fun q => (fderiv ℝ H (P q)).comp I
  have hc : ContinuousAt D (x,c) :=
    ((hd.continuousAt_fderiv (by simp)).comp hp.continuousAt).clm_comp continuousAt_const
  have he : ∀ᶠ q : E × CollarKey in 𝓝 (x,c),
      fderiv ℝ (fun v => K (q.1,v) (arcLabel q.2)) (0:XY) = D q := by
    obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (hA.and hB)
    have ht : Continuous (fun q : E × CollarKey => (q.1,(0:XY))) :=
      continuous_fst.prodMk continuous_const
    filter_upwards [hp.continuousAt.eventually (hd.eventually (by simp)),
      ht.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)] with q hq hu
    have hi : HasFDerivAt (fun v : XY => ((q.1,arcLabel q.2),v)) I (0:XY) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    apply HasFDerivAt.fderiv
    apply (((hq.differentiableAt (by simp)).hasFDerivAt).comp (0:XY) hi).congr_of_eventuallyEq
    have hv : Continuous (fun v : XY => (q.1,v)) := continuous_const.prodMk continuous_id
    filter_upwards [hv.continuousAt.preimage_mem_nhds (ho.mem_nhds hu)] with v hv'
    obtain ⟨h₁,h₂⟩ := hU hv'
    exact Prod.ext (h₁ _ (arc_label_mem q.2).1).symm (h₂ _ (arc_label_mem q.2).1).symm
  have hz : D (x,c) = 0 := by
    rw [← he.self_of_nhds]
    change fderiv ℝ (fun v => K (x,v) (arcLabel c)) (0:XY) = 0
    rw [show (fun v => K (x,v) (arcLabel c)) = (fun _ => K (x,0) (arcLabel c)) from
      funext fun v => h0 v _ (arc_label_mem c).1]
    exact (hasFDerivAt_const _ _).fderiv
  rw [← hz]
  exact hc.tendsto.congr' (Filter.EventuallyEq.symm he)

end Dust.Spectral.Spatial
