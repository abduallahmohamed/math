import Ring.RingMotion
import Ring.JetPost
import Ring.MovingGravity
import Ring.SpinFormula
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

def withGravity (h : 1 < a) := ContinuousLinearMap.inl ℝ (DiskOutput h) ℝ

def thinResidual (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) :
    let h : 1 < a := by linarith
    (motionGraph h × ℝ) → DiskOutput h × ℝ :=
  let h : 1 < a := by linarith
  fun z => ringMotion b hn (e.val,z) + withGravity h (movingGravity b hn e z)

lemma split_algebra {E : Type} [AddCommGroup E] (a f r t u : E) (he : u = t) :
    a + (f-r) - t = a-r-u+f := by rw [he]; abel

lemma residual_split (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    flatResidual ha hn = fun z => ringMotion b hn (0,z) + withGravity h (fixedGravity b hn z) := by
  intro h b
  funext z
  apply Prod.ext
  · exact split_algebra (accelPart h z) (fixedGravity b hn z)
      (restrictedFlat b hn (referenceCap b) (referenceInput b)) (spinPart h z)
      (spinOutput h (cubicSpin h (0,z))) (congrArg (spinOutput h) (cubicSpin_zero h z))
  · exact (add_zero _).symm

theorem thin_limit (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let b : 1 < a-1 := by linarith
    RestrictedJetLimit (thinResidual b hn) (flatResidual ha hn) 0 := by
  intro b
  let h : 1 < a := by linarith
  obtain ⟨s,hs,hg⟩ := gravity_near b hn
  have hp : RestrictedJetLimit (fun e => withGravity h ∘ movingGravity b hn e)
      (withGravity h ∘ fixedGravity b hn) 0 := by
    refine (gravity_limit b hn).post _ ⟨s,hs,?_⟩
    filter_upwards [hg] with e he
    intro hi y hy
    exact ⟨(he hi y hy).1,(he hi y hy).2.1⟩
  obtain ⟨t,ht,hd⟩ := slice_diff (ringMotion_smooth b hn)
  rw [residual_split ha hn]
  refine (jet_slice (ringMotion_smooth b hn)).add hp ⟨s ∩ t,inter_mem hs ht,?_⟩
  filter_upwards [hg,hd] with e he hd'
  intro hi y hy
  obtain ⟨hf,hf',_⟩ := he hi y hy.1
  obtain ⟨hm,hm'⟩ := hd' hi y hy.2
  exact ⟨hm,hm',(withGravity h).differentiableAt.comp y hf,
    (withGravity h).differentiableAt.comp y hf'⟩

end Dust.Spectral
