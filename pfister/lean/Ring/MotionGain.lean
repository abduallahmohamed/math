import Ring.DiskLapGain
import Ring.GainBranch
noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b s : ℝ} {U : XY → XY}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

def labelPair (k : ℕ) (U : XY → XY) (x : XY) : XY :=
  (labelLap^[k] (fun p => (U p).1) x,labelLap^[k] (fun p => (U p).2) x)

lemma PlaneValue.finite {hs : 1 < s} {f : XY → ℝ} (hp : PlaneValue hs f)
    (n : ℕ) (hn : 1 < s-n) : ContDiff ℝ n f := by
  obtain ⟨v,hv⟩ := hp
  have he : f = fun x => (sobolevEmbed hs v (Finite.xy.symm x)).re := by
    funext x
    rw [hv,Complex.ofReal_re]
  rw [he]
  exact Complex.reCLM.contDiff.comp ((embed_finite n hn v).comp Finite.xy.symm.contDiff)

lemma pair_disk_gain (k : ℕ) {hs : 1 < s} {ha : 1 < a}
    (hl : 1 < s-2*k) (hp : PlanePair hs U)
    (ho : ∀ x, 7/4 < rad x → ContDiffAt ℝ ∞ U x) (hc : HasCompactSupport U)
    (v : DiskVector ha) (he : ∀ x, rad x < 2 → labelPair k U x = vectorValue ha v x) :
    PlanePair (show 1 < a+2*k by linarith [(Nat.cast_nonneg (α:=ℝ) k)]) U := by
  have hn : 1 < s-((2*k : ℕ) : ℝ) := by push_cast; exact hl
  exact ⟨disk_lap_gain k hl (hp.1.finite _ hn) hp.1 (fun x hx => (ho x hx).fst)
    (hc.comp_left (g := Prod.fst) rfl) v.1 (fun x hx => congrArg Prod.fst (he x hx)),
    disk_lap_gain k hl (hp.2.finite _ hn) hp.2 (fun x hx => (ho x hx).snd)
    (hc.comp_left (g := Prod.snd) rfl) v.2 (fun x hx => congrArg Prod.snd (he x hx))⟩

lemma arcSecond_turn (hf : ContDiff ℝ 2 U) : arcSecond U = turnAccel U := by
  funext x
  apply Prod.ext
  · exact (congrArg (· + x.1) (turnD_add_coord hf.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) x)).trans
      (sub_add_cancel _ _)
  · exact (congrArg (· + x.2) (turnD_add_coord hf.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) x)).trans
      (sub_add_cancel _ _)

lemma labelPair_turn (k : ℕ) (hf : ContDiff ℝ (↑(2*k+2 : ℕ)) U) :
    labelPair k (arcSecond U) = turnAccel (labelPair k U) := by
  rw [arcSecond_turn (hf.of_le (by push_cast; exact le_add_self))]
  funext x
  exact Prod.ext (congrFun (labelLap_iter_turn₂ k hf.fst) x)
    (congrFun (labelLap_iter_turn₂ k hf.snd) x)

lemma arcSecond_smooth_at {x : XY} (hf : ContDiffAt ℝ ∞ U x) :
    ContDiffAt ℝ ∞ (arcSecond U) x := by
  have hd {f : XY → ℝ} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (turnD f) x :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_snd.neg.prodMk contDiffAt_fst)
  have hy : ContDiffAt ℝ ∞ (deform U) x := contDiffAt_id.add hf
  exact ((hd (hd hy.fst)).prodMk (hd (hd hy.snd))).add contDiffAt_id

theorem motion_gain (k : ℕ) {hs : 1 < s} {ha : 1 < a} {hb : 1 < b} {l : b ≤ a}
    {D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)}
    (hg : InverseGain ha hb l D) (hl : 1 < s-2*k-2)
    (hp : PlanePair hs U) (hq : PlanePair hs (arcSecond U))
    (ho : ∀ x, 7/4 < rad x → ContDiffAt ℝ ∞ U x)
    (hc : HasCompactSupport U) (hd : HasCompactSupport (arcSecond U))
    (z : motionGraph hb × ℝ)
    (hx : ∀ x, rad x < 2 → labelPair k U x = vectorValue hb z.1.val.1 x)
    (hy : ∀ x, rad x < 2 → turnAccel (labelPair k U) x = vectorValue hb z.1.val.2 x)
    (hr : diskResult hb (D z).1 ∈ range (lowerVector ha hb l)) :
    let h : 1 < a+2*k := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
    PlanePair h U ∧ PlanePair h (arcSecond U) := by
  intro h
  have hn : 1 < s-((2*k+2 : ℕ) : ℝ) := by push_cast; linarith
  have hf : ContDiff ℝ (↑(2*k+2 : ℕ)) U := (hp.1.finite _ hn).prodMk (hp.2.finite _ hn)
  obtain ⟨w,rfl⟩ := hg z hr
  refine ⟨pair_disk_gain k (by linarith) hp ho hc w.1.val.1 ?_,
    pair_disk_gain k (by linarith) hq (fun x h => arcSecond_smooth_at (ho x h)) hd w.1.val.2 ?_⟩
  · intro x hxx
    exact (hx x hxx).trans (lowerVector_value ha hb l w.1.val.1 ((arc_disk (by norm_num)).mpr hxx.le))
  · intro x hxx
    rw [labelPair_turn k hf]
    exact (hy x hxx).trans (lowerVector_value ha hb l w.1.val.2 ((arc_disk (by norm_num)).mpr hxx.le))
end Dust.Spectral
