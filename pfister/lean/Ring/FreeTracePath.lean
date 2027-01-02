import Ring.FreeTraceUnique

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {s a : ℝ} {k : 1 < s}

theorem free_trace_path (ba : 1 < a-1) (hs : 6 ≤ s) (ha : 3 < a) (ha' : a ≤ 5)
    (h : a ≤ s) {y : ℝ × StateAt k} {U : XY → XY}
    (he : ExtendedMotion k (vectorValue k (positionPart k y.2)) U) :
    ∃ T : XY → FreeArgs ba, ContinuousAt T 0 ∧
      T 0 = graphInput ba (lowerGraph k (show 1 < a by linarith) h y.2.1) ∧
      ∀ᶠ p in 𝓝 0, FreeTrace ba U p (T p) := by
  let b := s-2
  have hb : 3 < b := by unfold b; linarith
  have hb' : 1 < b := by linarith
  have hc : 1 < s-1 := by linarith
  have bc : 1 < s-1-1 := by linarith
  have hbc : s-1 = b+1 := by unfold b; ring
  have ho : MotionOrder (b+2*(0+1 : ℕ)) U := by
    rw [show b+2*(0+1 : ℕ) = s by unfold b; norm_num]
    exact ⟨k,he.2.2.2.1.1,he.2.2.2.2.1⟩
  obtain ⟨_,A,_,hA,_,hv⟩ := velocity_trace hc hb' (by linarith) hbc hb 0 ho
  let v := lowerVector k hc (by linarith) (positionPart k y.2)
  have hu : EqOn U (vectorValue hc v) (closedRegion 2) :=
    fun _ hx => (he.1 hx).trans (lowerVector_value k hc (by linarith) _ hx).symm
  obtain ⟨X,hX,_,hp,hw⟩ := force_input bc 1 (hr:=k) (by norm_num) he.2.2.2.1.1 v hu
  have hl : a ≤ s-1 := by linarith
  let T := fun p => freeLower bc ba hl (X p,A p)
  have ht : ∀ᶠ p in 𝓝 0, FreeTrace ba U p (T p) := by
    filter_upwards [hv,rad_cont.continuousAt.eventually
      (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad]))] with p hV hrad
    have hq : FreeTrace bc U p (X p,A p) :=
      ⟨hp p,hw p hrad.le,fun x hx => (hV x hx).2⟩
    exact hq.lower ba hl
  refine ⟨T,((freeLower bc ba hl).continuous.comp (hX.continuous.prodMk hA.continuous)).continuousAt,
    ht.self_of_nhds.unique ?_,ht⟩
  apply graphInput_trace ba (by linarith)
  · exact contDiff_id.add (he.2.1.of_le (by norm_num))
  intro x hx
  exact (he.1 hx).trans (lowerVector_value k (by linarith : 1 < a) h _ hx).symm

end Dust.Spectral.Spatial
