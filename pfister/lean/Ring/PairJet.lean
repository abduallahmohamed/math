import Ring.WordLift
noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
set_option maxHeartbeats 800000

def pairJet : ℕ → (XY → E) → E
  | 0, Y => Y 0
  | k+1, Y => pairJet k (pathDir (1,0) (pathDir (1,0) Y)) +
    pairJet k (pathDir (0,1) (pathDir (0,1) Y))

lemma wordD_append (l t : List XY) (X : XY → E) : wordD (l ++ t) X = wordD l (wordD t X) := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append,wordD,ih]

lemma pairJet_induct {Y : XY → E} {Z : XY → F} (P : E → F → Prop)
    (hp : ∀ x y u v, P x y → P u v → P (x+u) (y+v)) (k : ℕ)
    (h : ∀ l : List XY, l.length = 2*k → P (wordD l Y 0) (wordD l Z 0)) :
    P (pairJet k Y) (pairJet k Z) := by
  induction k generalizing Y Z with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [pairJet,pairJet]
    apply hp <;> apply ih <;> intro l hl
    · specialize h (l ++ [(1,0),(1,0)]) (by simp [hl]; omega)
      rw [wordD_append,wordD_append] at h
      exact h
    · specialize h (l ++ [(0,1),(0,1)]) (by simp [hl]; omega)
      rw [wordD_append,wordD_append] at h
      exact h

theorem pairJet_remainder (L : E →L[ℝ] F) (M : V →L[ℝ] W) {H : E → V} {G : F → W}
    {X : XY → E} {Y : XY → F} (k : ℕ) (hk : 1 ≤ k)
    (hx : ContDiffAt ℝ (↑(2*k-1 : ℕ)) X 0)
    (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (he : L ∘ X =ᶠ[𝓝 (0:XY)] Y)
    (hh : ContDiffAt ℝ ∞ H (X 0)) (hg : ContDiffAt ℝ ∞ G (L (X 0)))
    (hc : G ∘ L =ᶠ[𝓝 (X 0)] M ∘ H) :
    pairJet k (G ∘ Y) - fderiv ℝ G (Y 0) (pairJet k Y) ∈ range M := by
  apply pairJet_induct (fun a b => a - fderiv ℝ G (Y 0) b ∈ range M) _ k
  · intro l hl
    induction l using List.reverseRecOn with
    | nil => simp at hl; omega
    | append_singleton l v _ =>
      simp only [List.length_append,List.length_singleton] at hl
      obtain ⟨R,_,hr⟩ := word_lift L M l v 0
        (by rw [show l.length+0 = 2*k-1 by omega]; exact hx)
        (by rw [show l.length+1+0 = 2*k by omega]; exact hy) he hh hg hc
      exact ⟨R 0,by rw [hr.self_of_nhds,add_sub_cancel_right]⟩
  · rintro x y u v ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [map_add,ha,hb,map_add]
    abel
end Dust.Spectral
