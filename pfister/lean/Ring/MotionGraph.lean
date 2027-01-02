import Ring.LapRecovery
import Ring.WaveMap

noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 900000

def mirrorDisk (h : 1 < a) : Submodule ℝ (DiskVector h) where
  carrier := {V | Reflection h V}
  zero_mem' := by intro x _; simp [vectorValue,diskValue]
  add_mem' := by
    intro V W hv hw x hx
    have he (p : XY) : vectorValue h (V+W) p = vectorValue h V p + vectorValue h W p := by
      simp [vectorValue,diskValue]
    rw [he,hv x hx,hw x hx,he]
    simp [add_comm]
  smul_mem' := by
    intro t V hv x hx
    have he (p : XY) : vectorValue h (t • V) p = t • vectorValue h V p := by
      simp [vectorValue,diskValue]
    rw [he,hv x hx,he]
    simp

lemma vector_eval_cont (h : 1 < a) (x : XY) : Continuous (fun V => vectorValue h V x) := by
  let L := (realAt h (Finite.xy.symm x)).comp (extendH h)
  exact (L.continuous.comp continuous_fst).prodMk (L.continuous.comp continuous_snd)

lemma mirror_closed (h : 1 < a) : IsClosed (mirrorDisk h : Set (DiskVector h)) := by
  change IsClosed {V : DiskVector h | ∀ x ∈ closedRegion 2, vectorValue h V (x.1,-x.2) =
    ((vectorValue h V x).1,-(vectorValue h V x).2)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (vector_eval_cont h _)
    ((vector_eval_cont h x).fst.prodMk (vector_eval_cont h x).snd.neg)

instance mirror_complete (h : 1 < a) : CompleteSpace (mirrorDisk h) :=
  @IsClosed.completeSpace_coe _ _ _ _ (mirror_closed h)

def motionGraph (h : 1 < a) : Submodule ℝ (DiskVector h × DiskVector h) where
  carrier := {z | z.1 ∈ mirrorDisk h ∧ z.2 ∈ mirrorDisk h ∧
    ∀ k : ℤ, waveMap h k z.2 = (-((k:ℝ)^2)) • waveMap h k z.1}
  zero_mem' := ⟨(mirrorDisk h).zero_mem,(mirrorDisk h).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx',he⟩ ⟨hy,hy',hf⟩
    refine ⟨(mirrorDisk h).add_mem hx hy,(mirrorDisk h).add_mem hx' hy',fun k => ?_⟩
    simp only [Prod.fst_add,Prod.snd_add,map_add,he k,hf k,smul_add]
  smul_mem' := by
    rintro t x ⟨hx,hx',he⟩
    refine ⟨(mirrorDisk h).smul_mem t hx,(mirrorDisk h).smul_mem t hx',fun k => ?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,he k,smul_comm t]

theorem motionGraph_closed (h : 1 < a) :
    IsClosed (motionGraph h : Set (DiskVector h × DiskVector h)) := by
  change IsClosed {z : DiskVector h × DiskVector h | z.1 ∈ mirrorDisk h ∧ z.2 ∈ mirrorDisk h ∧
    ∀ k : ℤ, waveMap h k z.2 = (-((k:ℝ)^2)) • waveMap h k z.1}
  simp only [ofPred_and,ofPred_forall]
  refine ((mirror_closed h).preimage continuous_fst).inter
    (((mirror_closed h).preimage continuous_snd).inter (isClosed_iInter fun k => ?_))
  exact isClosed_eq ((waveMap h k).continuous.comp continuous_snd)
    ((continuous_const (y := -((k:ℝ)^2))).smul ((waveMap h k).continuous.comp continuous_fst))

instance graph_complete (h : 1 < a) : CompleteSpace (motionGraph h) :=
  @IsClosed.completeSpace_coe _ _ _ _ (motionGraph_closed h)

theorem graph_laps (ha : 1 < a-2) (z : motionGraph (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    ∀ r ∈ Ioc (0:ℝ) 2, deriv (deriv (lapValue h z.val.1 r)) = lapValue h z.val.2 r := by
  intro h r hr
  have hx : Reflection h z.val.1 := z.property.1
  have hy : Reflection h z.val.2 := z.property.2.1
  exact recover_laps hx.sym_lap hy.sym_lap (smooth_laps ha _) (smooth_laps ha _) z.property.2.2 hr

end Dust.Spectral
