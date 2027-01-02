import Ring.SpinProjection
import Ring.MassSpin
import Ring.EmbedC2

noncomputable section
open Dust.Finite Dust.Clock Set Real
open scoped ComplexConjugate
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 900000

lemma disk_c2 (ha : 1 < a-2) (v : DiskH (show 1 < a by linarith)) :
    ContDiff ℝ 2 (diskValue (show 1 < a by linarith) v) := by
  let h : 1 < a := by linarith
  exact Complex.reCLM.contDiff.comp ((embed_c2 ha (extendH h v)).comp Finite.xy.symm.contDiff)

theorem smooth_laps (ha : 1 < a-2) (V : DiskVector (show 1 < a by linarith)) :
    SmoothLaps (show 1 < a by linarith) V := by
  intro r _hr
  have h := (disk_c2 ha V.1).prodMk (disk_c2 ha V.2)
  have he : ContDiff ℝ 2 encode := (Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have ht : ContDiff ℝ 2 (fun θ => turnXY θ (r,0)) := by unfold turnXY; fun_prop
  exact he.comp (h.comp ht)

def Reflection (h : 1 < a) (V : DiskVector h) :=
  ∀ x ∈ closedRegion 2, vectorValue h V (x.1,-x.2) =
    ((vectorValue h V x).1,-(vectorValue h V x).2)

lemma Reflection.sym_lap {h : 1 < a} {V : DiskVector h} (hs : Reflection h V) : SymLap h V := by
  intro r hr θ
  have he := hs _ (turned_mem hr θ)
  simp only [turnXY,zero_mul,sub_zero,add_zero] at he
  apply Complex.ext <;> simp [rawLap,turnXY,asC,he]

/-- The centered linearized Newtonian motion and spin equation has trivial
kernel at every real Sobolev order greater than three. -/
theorem augmented_kernel (ha : 1 < a-2) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) (t : ℝ) :
    let h : 1 < a := by linarith
    let h' : 1 < a-1 := by linarith
    Reflection h V → SpinMotion h' hn V t → centerShift h V = 0 → V = 0 ∧ t = 0 := by
  intro h h' hs he hz
  have hc := smooth_laps ha V
  have hp := spin_projection h' hn V t hs.sym_lap hc he
  have ht := normalizedWeight_spec.1.spin_zero (amplitude_cont h' (waveDisk h 2 V)) hp
  subst t
  have hm : LinearMotion h' hn V := by
    intro r hr θ
    exact (he r hr θ).trans Complex.ofReal_zero
  exact ⟨centered_kernel h' hn V hs.sym_lap hc hm hz,rfl⟩

end Dust.Spectral
