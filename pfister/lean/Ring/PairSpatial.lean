import Ring.PairJet
noncomputable section
open Dust.Finite Filter Topology Set
namespace Dust.Spectral
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 800000

theorem pairJet_lower (L : E →L[ℝ] F) {X : XY → E} {Y : XY → F} (k : ℕ)
    (hx : ContDiffAt ℝ (↑(2*k : ℕ)) X 0) (he : L ∘ X =ᶠ[𝓝 (0:XY)] Y) :
    L (pairJet k X) = pairJet k Y := by
  apply pairJet_induct (fun x y => L x = y) _ k
  · intro l hl
    exact (word_lower L l (by rw [hl]; exact hx) he).eq_of_nhds
  · intro x y u v h₁ h₂
    rw [map_add,h₁,h₂]

lemma pairJet_add {X Y : XY → E} (k : ℕ)
    (hx : ContDiffAt ℝ (↑(2*k : ℕ)) X 0) (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0) :
    pairJet k (X+Y) = pairJet k X + pairJet k Y := by
  let L := ContinuousLinearMap.fst ℝ E E
  let R := ContinuousLinearMap.snd ℝ E E
  have h := hx.prodMk hy
  have hl := pairJet_lower L (Y:=X) k h (EventuallyEq.refl _ _)
  have hr := pairJet_lower R (Y:=Y) k h (EventuallyEq.refl _ _)
  have ha := pairJet_lower (L+R) (Y:=X+Y) k h (EventuallyEq.refl _ _)
  rw [← ha,add_apply,hl,hr]

lemma pairJet_scalar (k : ℕ) {f : XY → ℝ} (hf : ContDiffAt ℝ (↑(2*k : ℕ)) f 0) :
    pairJet k f = (labelLap^[k]) f 0 := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h (v : XY) : ContDiffAt ℝ (↑(2*k : ℕ)) (pathDir v (pathDir v f)) 0 :=
      pathDir_regular v _ (pathDir_regular v _ (by rw [show 2*k+1+1 = 2*(k+1) by omega]; exact hf))
    have ht := pairJet_add k (h (1,0)) (h (0,1))
    rw [pairJet,← ht,Function.iterate_succ_apply]
    exact ih ((h (1,0)).add (h (0,1)))

theorem pairJet_at {X : XY → E} (k : ℕ) (hx : ContDiffAt ℝ (↑(2*k : ℕ)) X 0)
    (P : E →L[ℝ] XY) (U : XY → XY) (x : XY)
    (he : ∀ᶠ v in 𝓝 (0:XY), P (X v) = U (x+v)) :
    P (pairJet k X) = labelPair k U x := by
  have ht (f : XY → ℝ) : labelLap^[k] (fun v => f (x+v)) = fun v => labelLap^[k] f (x+v) := by
    have hd (g : XY → ℝ) (u : XY) :
        labelDir u (fun v => g (x+v)) = fun v => labelDir u g (x+v) := by
      funext v
      unfold labelDir
      rw [fderiv_comp_add_left]
    clear hx
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      funext v
      simp only [labelLap,hd]
  have h (L : XY →L[ℝ] ℝ) : L (P (pairJet k X)) = labelLap^[k] (fun v => L (U v)) x := by
    have hh : (L.comp P) ∘ X =ᶠ[𝓝 (0:XY)] fun v => L (U (x+v)) :=
      he.mono fun _ q => congrArg L q
    have hc := ((L.comp P).contDiff.contDiffAt.comp 0 hx).congr_of_eventuallyEq hh.symm
    refine (pairJet_lower (L.comp P) k hx hh).trans ((pairJet_scalar k hc).trans ?_)
    simpa only [add_zero] using congrFun (ht (fun v => L (U v))) 0
  exact Prod.ext (h (ContinuousLinearMap.fst ℝ ℝ ℝ)) (h (ContinuousLinearMap.snd ℝ ℝ ℝ))
end Dust.Spectral
