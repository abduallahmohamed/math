import Ring.FiniteDisk
import Ring.PrimitiveFamily
import Ring.SoftRadius

noncomputable section
open Dust.Finite Dust.Clock
open scoped ComplexConjugate ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 900000

def softPhase (j : ℤ) (x : XY) : ℂ :=
  match j with
  | .ofNat n => (asC x / (softRad x : ℂ)) ^ n
  | .negSucc n => (conj (asC x / (softRad x : ℂ))) ^ (n+1)

lemma softPhase_smooth (j : ℤ) : ContDiff ℝ ∞ (softPhase j) := by
  have hc : ContDiff ℝ ∞ asC := Complex.equivRealProdCLM.symm.contDiff
  have hr : ContDiff ℝ ∞ (fun x => asC x / (softRad x : ℂ)) := by
    simp only [div_eq_mul_inv,← Complex.ofReal_inv]
    exact hc.mul (Complex.ofRealCLM.contDiff.comp
      (softRad_smooth.inv (fun x => (softRad_pos x).ne')))
  cases j with
  | ofNat n => exact hr.pow n
  | negSucc n => exact (Complex.conjCLE.contDiff.comp hr).pow (n+1)

lemma softPhase_outer (j : ℤ) (x : XY) (hx : 1/3 ≤ rad x) :
    softPhase j x = (circleMap 0 1 (asC x).arg)^j := by
  have he : asC x / (softRad x : ℂ) = circleMap 0 1 (asC x).arg := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (softRad_pos x).ne'),
      softRad_eq x hx,← asC_norm,mul_comm]
    simp [circleMap_zero]
  cases j with
  | ofNat n => simp [softPhase,he]
  | negSucc n =>
    rw [softPhase,he,← Complex.inv_eq_conj (z := circleMap 0 1 (asC x).arg) (by simp),
      inv_pow,zpow_negSucc]

theorem polar_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : ℕ} (hs : 1 < (s:ℝ)) (F : Family E s) (j : ℤ)
    (hz : ∀ u r, 0 < r → r ≤ 1/3 → F.val u r = 0) :
    ∃ L : E →L[ℝ] DiskVector hs, ∀ u (x : XY), x ∈ closedRegion 2 →
      asC (vectorValue hs (L u) x) = (F.val u (softRad x):ℂ) * (circleMap 0 1 (asC x).arg)^j := by
  let G : XY → XY := Complex.equivRealProdCLM ∘ softPhase j
  let f := fun u x => F.val u (softRad x) • G x
  have hg : ContDiff ℝ s G :=
    Complex.equivRealProdCLM.contDiff.comp ((softPhase_smooth j).of_le (by simp))
  have hf (u : E) : ContDiff ℝ s (f u) :=
    ((F.diff u).comp (softRad_smooth.of_le (by simp))).smul hg
  have hc (x : XY) : Continuous (fun u => f u x) :=
    (F.cont.comp (continuous_id.prodMk (continuous_const (y := softRad x)))).smul continuous_const
  obtain ⟨L,hl⟩ := disk_closed hs f (fun u => finite_disk hs (hf u)) (fun x _ => hc x)
    (fun u v x => by simp only [f,F.add,add_smul])
    (fun t u x => by simp only [f,F.scale,mul_smul])
  refine ⟨L,fun u x hx => ?_⟩
  rw [hl u x hx]
  have he : asC (f u x) = (F.val u (softRad x) : ℂ) * softPhase j x := by
    apply Complex.ext <;> simp [asC,f,G]
  rw [he]
  rcases le_total (1/3 : ℝ) (rad x) with h|h
  · rw [softPhase_outer j x h]
  · rw [hz u _ (softRad_pos x) (softRad_le x h),Complex.ofReal_zero,zero_mul,zero_mul]

end Dust.Spectral
