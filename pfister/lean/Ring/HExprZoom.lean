import Ring.FamilyLift
import Ring.ShellDilation
import Ring.HExpr

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Restrict the variation to the ball of radius two while retaining zero
variation at the base parameter. -/
theorem family_ball {F : P × Space → ℝ} {c : ℝ} (hf : ContDiff ℝ ∞ F)
    (h0 : ∀ x, F (0,x) = c) :
    ∃ z : P → Coeff, ContDiff ℝ ∞ z ∧ z 0 = 0 ∧
      ∀ y x, radial x ≤ 2 → hRead x (hPure (z y)) = ((F (y,x) - c : ℝ) : ℂ) := by
  obtain ⟨χ,h₁,h₂⟩ := ball_cut (show (0:ℝ) < 1 by norm_num)
  let G := fun q : P × Space => χ.val q.2 * (F (q.1,(2:ℝ) • q.2) - c)
  have hg : ContDiff ℝ ∞ G :=
    (χ.smooth.comp contDiff_snd).mul ((hf.comp
      (contDiff_fst.prodMk ((contDiff_const (c := (2:ℝ))).smul contDiff_snd))).sub contDiff_const)
  have hz (y : P) (x : Space) (hx : 2 ≤ radial x) : G (y,x) = 0 := by
    simp [G,h₂ _ (by linarith : 2 * 1 ≤ radial x)]
  have hs : (3:ℝ)/2 < 2 := by norm_num
  obtain ⟨z,hd,he⟩ := family_lift_eval hg hz hs
  obtain ⟨T,ht⟩ := dilation_exists hs (2:ℝ)⁻¹ (by norm_num)
  refine ⟨T ∘ z,T.contDiff.comp hd,?_,?_⟩
  · have h : z 0 = 0 := by
      apply sobolevEmbed_injective hs
      ext1 p
      simp [he,G,h0]
    simp [h]
  intro y x hx
  rw [Function.comp_apply,hRead_pure,ht,he,WithLp.ofLp_smul]
  have hχ : χ.val ((2:ℝ)⁻¹ • x) = 1 := h₁ _ (by
    rw [radial_scale,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith)
  simp [G,hχ,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

variable {D : P → Space → Prop}

theorem h_expr_ball {F : P × Space → ℝ} {c : ℝ}
    (hD : ∀ y x, D y x → radial x ≤ 2)
    (hf : ContDiff ℝ ∞ F) (h0 : ∀ x, F (0,x) = c) :
    HExpr D (fun y x => F (y,x)) c := by
  obtain ⟨z,hd,hz,he⟩ := family_ball hf h0
  have hs : ContDiff ℝ ∞ (fun y => hConst c + hPure (z y)) :=
    contDiff_const.add (hPure.contDiff.comp hd)
  refine ⟨_,by simp [hz],Eventually.of_forall (fun y => hs.contDiffAt (x := y)),?_⟩
  apply Eventually.of_forall
  intro y x hx
  rw [map_add,hRead_const,he y x (hD y x hx),Complex.ofReal_sub]
  ring

theorem h_expr_zoom {f : Space → ℝ} {q : P × Space → Space} {p : Space}
    (hD : ∀ y x, D y x → radial x ≤ 2)
    (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q) (h0 : ∀ x, q (0,x) = p) :
    HExpr D (fun y x => f (q (y,x))) (f p) :=
  h_expr_ball hD (hf.comp hq) (fun x => congrArg f (h0 x))

end Dust.Spectral.Spatial
