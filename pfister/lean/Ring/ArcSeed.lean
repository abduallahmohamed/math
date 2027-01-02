import Ring.ArcRadial

noncomputable section
open Dust.Finite Dust.Clock Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral

def fullState (u : XY → XY) (r θ : ℝ) : OrbitState :=
  (deform u (turnXY θ (r,0)),velocity (deform u) (turnXY θ (r,0)))

def arcReflect (z : OrbitState) : OrbitState :=
  ((z.1.1,-z.1.2),(-z.2.1,z.2.2))

lemma fullState_neg {u : XY → XY} (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
    fullState u r (-θ) = arcReflect (fullState u r θ) := by
  let X := deform u
  have hx : ContDiff ℝ 2 X := contDiff_id.add hu
  let F := fun s => X (turnXY s (r,0))
  let V := fun s => velocity X (turnXY s (r,0))
  have hf (s : ℝ) : F (-s) = ((F s).1,-(F s).2) := by
    have ht : turnXY (-s) (r,0) = ((turnXY s (r,0)).1,-(turnXY s (r,0)).2) := by simp [turnXY]
    unfold F X deform
    rw [ht,hm _ (turned_mem hr s)]
    simp [add_comm]
  have hd (s : ℝ) : HasDerivAt F (V s) s :=
    (turnD_lap (hx.fst.of_le (by norm_num)) r s).prodMk (turnD_lap (hx.snd.of_le (by norm_num)) r s)
  have hg : HasDerivAt (fun s => F (-s)) ((-1:ℝ) • V (-θ)) θ :=
    (hd (-θ)).scomp θ (hasDerivAt_id' θ).neg
  have he : HasDerivAt (fun s => F (-s)) ((V θ).1,-(V θ).2) θ := by
    rw [show (fun s => F (-s)) = (fun s => ((F s).1,-(F s).2)) from funext hf]
    exact (turnD_lap (hx.fst.of_le (by norm_num)) r θ).prodMk
      (turnD_lap (hx.snd.of_le (by norm_num)) r θ).neg
  have hv := hg.unique he
  rw [neg_one_smul] at hv
  have hv' := congrArg Neg.neg hv
  rw [neg_neg] at hv'
  exact Prod.ext (hf θ) (show V (-θ) = (-(V θ).1,(V θ).2) by simpa using hv')

theorem RadialArcs.seed {J : ArcPath →L[ℝ] ArcPath} {e t : ℝ} {u : XY → XY}
    (h : RadialArcs J e t u) (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (r : CollarRadius) (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    ∃ X : ℝ → OrbitState, (∀ᶠ q in 𝓝 r.val, ContDiffAt ℝ ∞ X q) ∧
      ∀ᶠ q in 𝓝[Icc (7/4:ℝ) 2] r.val, X q = fullState u q θ := by
  obtain ⟨ψ,ha,hb⟩ := h r
  let Y := fun (s : ArcTime) (q : ℝ) => (ψ q).1 s
  have hy (s : ArcTime) : ∀ᶠ q in 𝓝 r.val, ContDiffAt ℝ ∞ (Y s) q := by
    filter_upwards [hb] with q hq
    exact (ContinuousMap.evalCLM ℝ (M := OrbitState) s).contDiff.contDiffAt.comp q hq.1.fst
  by_cases ht : 0 ≤ θ
  · let s : ArcTime := ⟨θ,ht,hθ.2⟩
    refine ⟨Y s,hy s,?_⟩
    filter_upwards [ha] with q hq
    exact hq s
  · let s : ArcTime := ⟨-θ,by linarith,by linarith [hθ.1]⟩
    refine ⟨arcReflect ∘ Y s,?_,?_⟩
    · have hc : ContDiff ℝ ∞ arcReflect := by unfold arcReflect; fun_prop
      filter_upwards [hy s] with q hq
      exact hc.contDiffAt.comp q hq
    · filter_upwards [ha,self_mem_nhdsWithin] with q hq hq'
      have hi : q ∈ Ioc (0:ℝ) 2 := ⟨by linarith [hq'.1],hq'.2⟩
      change arcReflect ((ψ q).1 s) = _
      rw [hq s]
      change arcReflect (fullState u q (-θ)) = _
      rw [← fullState_neg hu hm hi,neg_neg]

end Dust.Spectral
