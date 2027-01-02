import Ring.WordStep
noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
set_option maxHeartbeats 800000

theorem word_lift (L : E →L[ℝ] F) (M : V →L[ℝ] W) {H : E → V} {G : F → W}
    {X : XY → E} {Y : XY → F} (l : List XY) (v : XY) (q : ℕ)
    (hx : ContDiffAt ℝ (↑(l.length+q : ℕ)) X 0)
    (hy : ContDiffAt ℝ (↑(l.length+1+q : ℕ)) Y 0)
    (he : L ∘ X =ᶠ[𝓝 (0:XY)] Y)
    (hh : ContDiffAt ℝ ∞ H (X 0)) (hg : ContDiffAt ℝ ∞ G (L (X 0)))
    (hc : G ∘ L =ᶠ[𝓝 (X 0)] M ∘ H) :
    ∃ R : XY → V, ContDiffAt ℝ q R 0 ∧ ∀ᶠ x in 𝓝 (0:XY),
      wordD (l ++ [v]) (G ∘ Y) x =
        M (R x) + fderiv ℝ G (Y x) (wordD (l ++ [v]) Y x) := by
  induction l generalizing q with
  | nil =>
    refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    have hG : ContDiffAt ℝ 1 G (Y 0) := by
      rw [← he.eq_of_nhds]
      exact hg.of_le (by simp)
    have hY : ContDiffAt ℝ 1 Y 0 := hy.of_le (by simp)
    filter_upwards [hY.eventually (by simp),hY.continuousAt.eventually (hG.eventually (by simp))]
      with x h₁ h₂
    simp only [List.nil_append,wordD,pathDir,map_zero,zero_add,
      fderiv_comp x (h₂.differentiableAt (by simp)) (h₁.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
  | cons u l ih =>
    obtain ⟨R,hR,hr⟩ := ih (q+1)
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hx)
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hy)
    let w := l ++ [v]
    have hx' : ContDiffAt ℝ (↑(w.length+q : ℕ)) X 0 := by simpa [w] using hx
    have hy' : ContDiffAt ℝ (↑(w.length+(1+q) : ℕ)) Y 0 := by
      rw [show w.length+(1+q) = (u::l).length+1+q by simp only [w,List.length_append,List.length_cons,List.length_nil]; omega]; exact hy
    have hX : ContDiffAt ℝ (↑(q+1 : ℕ)) X 0 := hx.of_le (by exact Nat.cast_le.mpr (by simp only [List.length_cons]; omega))
    have hB := word_regular w q hx'
    refine ⟨fun x => pathDir u R x + fderiv ℝ (fderiv ℝ H) (X x) (pathDir u X x) (wordD w X x),
      (pathDir_regular u q hR).add (word_hessian_regular u q hX hB hh),?_⟩
    have he' := word_lower L w (hx'.of_le (by simp)) he
    have hY : ContDiffAt ℝ 1 (wordD w Y) 0 := (word_regular w (1+q) hy').of_le (by simp)
    have hd : ContDiffAt ℝ 1 X 0 := hX.of_le (by simp)
    have hR' : ContDiffAt ℝ 1 R 0 := hR.of_le (by simp)
    have ha : ContDiffAt ℝ 2 H (X 0) := hh.of_le (by simp)
    have hb : ContDiffAt ℝ 2 G (L (X 0)) := hg.of_le (by simp)
    filter_upwards [he.eventuallyEq_nhds,he',hr.eventually_nhds,
      hd.eventually (by simp),hY.eventually (by simp),hR'.eventually (by simp),
      hd.continuousAt.eventually (ha.eventually (by simp)),
      hd.continuousAt.eventually (L.continuous.continuousAt.eventually (hb.eventually (by simp))),
      hd.continuousAt.eventually hc.eventuallyEq_nhds] with x e₁ e₂ e₃ dx dy dr dh dg e₄
    exact word_step L M u (wordD w X x) (dx.differentiableAt (by simp)) e₁
      (dy.differentiableAt (by simp)) e₂ (dr.differentiableAt (by simp)) dh dg e₄ e₃
end Dust.Spectral
