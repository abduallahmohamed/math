import Ring.MotionGain

open Dust.Finite Dust.Clock Dust.Spin Set
namespace Dust.Spectral
variable {a : ℝ}

/-- The graph condition follows from agreement on the closed disk. No
derivatives of the chosen Sobolev extensions outside the disk are used. -/
theorem graph_converse_turn (ha : 1 < a-2)
    {V W : DiskVector (show 1 < a by linarith)} {F : XY → XY}
    (hf : ContDiff ℝ 2 F) :
    let h : 1 < a := by linarith
    Reflection h V → Reflection h W →
    (∀ x ∈ closedRegion 2, F x = vectorValue h V x) →
    (∀ x ∈ closedRegion 2, turnAccel F x = vectorValue h W x) →
    (V,W) ∈ motionGraph h := by
  intro h hv hw hV hW
  apply graph_converse ha hv hw
  intro r hr
  have he : lapValue h V r = fun θ => encode (F (turnXY θ (r,0))) := by
    funext θ
    rw [hV _ (turned_mem hr θ)]
    rfl
  rw [he]
  let f := fun y => (F y).1
  let g := fun y => (F y).2
  have h₁ : ContDiff ℝ 2 f := hf.fst
  have h₂ : ContDiff ℝ 2 g := hf.snd
  change deriv (deriv (fun θ => encode (f (turnXY θ (r,0)), g (turnXY θ (r,0))))) = _
  rw [turnD_lap_encode (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num)),
    turnD_lap_encode (turnD_c1 h₁) (turnD_c1 h₂)]
  funext θ
  exact congrArg encode (hW _ (turned_mem hr θ))

lemma labelPair_c2 (k : ℕ) {U : XY → XY} (hu : ContDiff ℝ (↑(2*k+2 : ℕ)) U) :
    ContDiff ℝ 2 (labelPair k U) := by
  have aux (n : ℕ) {f : XY → ℝ} (hf : ContDiff ℝ (↑(2*n+2 : ℕ)) f) :
      ContDiff ℝ 2 (labelLap^[n] f) := by
    induction n generalizing f with
    | zero => simpa using hf
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      apply labelLap_diff
      rwa [show 2*n+2+2 = 2*(n+1)+2 by omega]
  exact (aux k hu.fst).prodMk (aux k hu.snd)

/-- Apply the graph converse after commuting the label Laplacian with
the second angular derivative of the extended motion. -/
theorem graph_converse_labelPair (ha : 1 < a-2) (k : ℕ)
    {V W : DiskVector (show 1 < a by linarith)} {U : XY → XY}
    (hu : ContDiff ℝ (↑(2*k+2 : ℕ)) U) :
    let h : 1 < a := by linarith
    Reflection h V → Reflection h W →
    (∀ x ∈ closedRegion 2, labelPair k U x = vectorValue h V x) →
    (∀ x ∈ closedRegion 2, labelPair k (arcSecond U) x = vectorValue h W x) →
    (V,W) ∈ motionGraph h := by
  intro h hv hw hV hW
  rw [labelPair_turn k hu] at hW
  exact graph_converse_turn ha (labelPair_c2 k hu) hv hw hV hW

end Dust.Spectral
