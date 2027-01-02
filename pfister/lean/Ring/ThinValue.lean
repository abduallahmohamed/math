import Ring.ThinBalance

noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

private lemma residual_value (h : 1 < a) (A R S G : DiskVector h) (x : XY) :
    vectorValue h (A - R - S + G) x =
      vectorValue h A x - vectorValue h R x + vectorValue h G x - vectorValue h S x := by
  rw [add_sub_right_comm]
  simp [vectorValue,diskValue]

/-- Evaluate the entire thin residual on a common neighborhood, including
states that do not solve the balance equation. -/
theorem thin_value (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ t ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, let u := vectorValue h (positionPart h z)
      ∀ᵐ x ∂volume, x ∈ closedRegion 2 →
        vectorValue h (diskResult h (thinResidual b hn ⟨e,he⟩ z).1) x =
          speedSq x • (vectorValue h z.1.val.2 x - x) + ringField e u x -
          (z.2 / (1+e*(deform u x).1)^3,0) := by
  intro h
  obtain ⟨s,hs,hg⟩ := gravity_near b hn
  obtain ⟨t,ht,hv⟩ := spin_small h
  refine ⟨s ∩ t,inter_mem hs ht,?_⟩
  filter_upwards [hg,hv] with e he hv'
  intro hi z hz u
  have hf := (he hi z hz.1).2.2
  filter_upwards [ringField_ae hf] with x hx
  intro hd
  have hb := residual_value h (clockTimes h z.1.val.2)
    (diskResult h (restrictedFlat b hn (referenceCap b) (referenceInput b)))
    (cubicSpin h (e,z)) (diskResult h (movingGravity b hn ⟨e,hi⟩ z)) x
  rw [clockTimes_apply h _ hd,reference_force b hn x hd,hx hd,
    cubicSpin_apply h _ (hv' z hz.2) x hd,← smul_sub] at hb
  exact hb

end Dust.Spectral
