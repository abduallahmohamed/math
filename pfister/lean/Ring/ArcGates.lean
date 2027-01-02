import Ring.HalfTurn

noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral
variable {u : XY → XY} {r : ℝ}

lemma orbit_gate (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (hr : r ∈ Ioc (0:ℝ) 2) {θ : ℝ} (hθ : sin θ = 0) :
    gate (deform u (turnXY θ (r,0)),deriv (fun s => deform u (turnXY s (r,0))) θ) = 0 := by
  let f := fun s => deform u (turnXY s (r,0))
  have hcos : cos (2*θ) = 1 := by
    rw [cos_two_mul']
    linarith [sin_sq_add_cos_sq θ,congrArg (fun t : ℝ => t^2) hθ]
  have hs (s : ℝ) : f (2*θ-s) = ((f s).1,-(f s).2) := by
    have ht : turnXY (2*θ-s) (r,0) = ((turnXY s (r,0)).1,-(turnXY s (r,0)).2) := by
      simp [turnXY,cos_sub,sin_sub,hcos,sin_two_mul,hθ]
    unfold f deform
    rw [ht,hm _ (turned_mem hr s)]
    simp [add_comm]
  have ht : 2*θ-θ = θ := by ring
  have hy : (f θ).2 = 0 := by
    have he := hs θ
    rw [ht] at he
    have hh : (f θ).2 = -(f θ).2 := congrArg Prod.snd he
    linarith
  have hf : ContDiff ℝ 2 f := by
    have hx : ContDiff ℝ 2 (deform u) := contDiff_id.add hu
    exact hx.comp (show ContDiff ℝ 2 (fun s => turnXY s (r,0)) by unfold turnXY; fun_prop)
  let g := fun s => (f s).1
  have hg : HasDerivAt g (deriv f θ).1 θ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ
      ((hf.differentiable (by norm_num)) θ).hasDerivAt
  have hd : HasDerivAt g (deriv f θ).1 (2*θ-θ) := ht.symm ▸ hg
  have he : g ∘ (fun s => 2*θ-s) = g := by
    funext s
    simp [g,hs s]
  have hb := hd.comp θ ((hasDerivAt_id' θ).const_sub (2*θ))
  rw [he,mul_neg_one] at hb
  have hx := hg.unique hb
  exact Prod.ext hy (show (deriv f θ).1 = 0 by linarith)

theorem arc_gates (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (hr : r ∈ Ioc (0:ℝ) 2) :
    gate (deform u (turnXY 0 (r,0)),deriv (fun s => deform u (turnXY s (r,0))) 0) = 0 ∧
    gate (deform u (turnXY π (r,0)),deriv (fun s => deform u (turnXY s (r,0))) π) = 0 :=
  ⟨orbit_gate hu hm hr sin_zero,orbit_gate hu hm hr sin_pi⟩

end Dust.Spectral
