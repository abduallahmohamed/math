import Ring.SmoothForce
noncomputable section
open Dust.Finite Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {r : ℝ} {n : ℕ}

lemma lift_smooth {hr : 1 < r-1} {h : 1 < r} {F G : ForceParam → Pair}
    {x : DiskInput hr} (hc : ContDiffAt ℝ ∞ F (liftP hr x))
    (he : ∀ᶠ y in 𝓝 x, F (liftP hr y) = G (liftP hr y)) :
    ContDiffAt ℝ ∞ (readP h ∘ G ∘ liftP hr) x := by
  have hf : ContDiffAt ℝ ∞ (F ∘ liftP hr) x := hc.comp x (liftP hr).contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (G ∘ liftP hr) x := hf.congr_of_eventuallyEq (he.mono fun _ h => h.symm)
  exact (readP h).contDiff.contDiffAt.comp x hg

theorem smooth_restriction (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ x : DiskInput hr, ‖(liftP hr x).1‖ < η → ‖(liftP hr x).2‖ < A →
      ContDiffAt ℝ ∞ (restrictedRing hr hn A ⟨e,he⟩) x ∧
      ContDiffAt ℝ ∞ (restrictedFlat hr hn A) x := by
  obtain ⟨B,η,hη,hs⟩ := disk_smooth_force hr hn A
  refine ⟨η,hη,?_⟩
  filter_upwards [hs] with e hh
  obtain ⟨hi,hf⟩ := hh
  intro he x hx hw
  have heq : ∀ᶠ y in 𝓝 x,
      divDisk hr (show r-1 ≤ 2*n by linarith) B e (radialGood 1 0 hi) (radialGood 0 1 hi)
        (liftP hr y) = planeRing hr hn A ⟨e,he⟩ (liftP hr y) ∧
      divDisk hr (show r-1 ≤ 2*n by linarith) B 0 (flatGood 1 0) (flatGood 0 1)
        (liftP hr y) = planeFlat hr hn A (liftP hr y) := by
    filter_upwards [((liftP hr).continuous.fst.norm.tendsto x).eventually (gt_mem_nhds hx),
      ((liftP hr).continuous.snd.norm.tendsto x).eventually (gt_mem_nhds hw)] with y hy hv
    let z := diskArgs hr y
    have hz := (hf (liftP hr y) hy hv).2.2 (lift_shape hr z) (lift_weight hr z)
      (weight_support hr z.2)
    exact ⟨hz.1,hz.2.1⟩
  have hc := hf (liftP hr x) hx hw
  exact ⟨lift_smooth hc.1 (heq.mono fun _ h => h.1),
    lift_smooth hc.2.1 (heq.mono fun _ h => h.2)⟩
end Dust.Spectral
