import Ring.LinearResponse
import Ring.QuotientBound
import Ring.CompactSelection
import Ring.SmoothPair
import Ring.LocalGeometry

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force
variable {ε a b m H R : ℝ} {X : Plane → Plane} {w : Plane → ℝ}
    {V : ℝ → Plane → Plane} {g : ℝ → Plane → ℝ} {p q : Plane}

def triple (ε : ℝ) (X : Plane → Plane) (p q : Plane) : ℝ × ℝ × ℝ :=
  (1+ε*X q 0, (X p-X q) 0, (X p-X q) 1)

lemma triple_limit {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hv : ∀ t, |V t q 0| ≤ H) (hd : ∀ t, ‖V t p-V t q‖ ≤ H*‖p-q‖) :
    Tendsto (fun t => triple ε (shift X (V t) (r t)) p q) (𝓝[>] (0:ℝ))
      (𝓝 (triple ε X p q)) := by
  have hs := selection_mul (g := fun t => V t q 0) (fun t => hv t) hr
  have hx (j : Fin 2) := selection_mul (g := fun t => (V t p-V t q) j)
    (fun t => (PiLp.norm_apply_le _ j).trans (hd t)) hr
  have h := (((hs.const_add (X q 0)).const_mul ε).const_add 1).prodMk_nhds
    (((hx 0).const_add ((X p-X q) 0)).prodMk_nhds ((hx 1).const_add ((X p-X q) 1)))
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with t
  simp only [triple, shift, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  congr 1
  · ring
  · congr 1 <;> ring

theorem pair_taylor {W : ℝ} (he : 0 < ε) (hm : 0 < m)
    (hp : p ∈ ball 0 R) (hq : q ∈ ball 0 R) (hn : q ≠ p)
    (hc : Chart ε R m X)
    (hpath : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 t, Chart ε R m (shift X (V t) r))
    (hv : ∀ t, |V t q 0| ≤ H) (hl : ∀ t, ‖V t p-V t q‖ ≤ H*‖p-q‖)
    (hg : ∀ t, ‖g t q‖ ≤ W) :
    Tendsto (fun t => (kernel ε a b (shift X (V t) t) (shiftW w (g t) t) p q -
      kernel ε a b X w p q)/t - linearResponse ε a b X w (V t) (g t) p q)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  let F (t : ℝ) := (kernel ε a b (shift X (V t) t) (shiftW w (g t) t) p q -
    kernel ε a b X w p q)/t
  let G (t r : ℝ) := dkernel ε a b (shift X (V t) r) (V t) w p q +
    kernel ε a b (shift X (V t) t) (g t) p q
  have pick : ∀ t : ℝ, ∃ r : ℝ, 0 < t → (∀ s ∈ Icc 0 t, Chart ε R m (shift X (V t) s)) →
      r ∈ Ioo 0 t ∧ F t = G t r := by
    intro t
    by_cases h : 0 < t ∧ ∀ s ∈ Icc 0 t, Chart ε R m (shift X (V t) s)
    · obtain ⟨r,hr,eq⟩ := quotient_eq (a := a) (b := b) (w := w) (g := g t)
        (X := X) (V := V t) he hm h.1 hn (fun s hs => (h.2 s hs).radii p hp)
        (fun s hs => (h.2 s hs).radii q hq) (fun s hs => (h.2 s hs).stretch p hp q hq)
      exact ⟨r, fun _ _ => ⟨hr,eq⟩⟩
    · exact ⟨0, fun ht hy => False.elim (h ⟨ht,hy⟩)⟩
  choose r hr using pick
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr' : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · filter_upwards [self_mem_nhdsWithin,hpath] with t ht h using (hr t ht h).1.1.le
    · filter_upwards [self_mem_nhdsWithin,hpath] with t ht h using (hr t ht h).1.2.le
  have hs : 0 < 1+ε*X q 0 := lt_of_lt_of_le (by norm_num) (hc.radii q hq).1
  have ht : 0 < 1+ε*X q 0+ε*(X p-X q) 0 := by
    rw [PiLp.sub_apply]
    linarith [(hc.radii p hp).1]
  have hd : 0 < (X p-X q) 0 ^ 2 + (X p-X q) 1 ^ 2 := by
    rw [← coords]
    exact sq_pos_of_pos ((mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le
      (hc.stretch p hp q hq))
  have c (v u z : ℝ) := (diff_continuousAt (a := a) (b := b) (v := v) (u := u) (w := z)
    he hs ht hd).tendsto.comp (triple_limit (ε := ε) (X := X) hr' hv hl)
  have k := (force_continuousAt (a := a) (b := b) he hs ht hd).tendsto.comp
    (triple_limit (ε := ε) (X := X) hi hv hl)
  have d (j : Fin 2) (t : ℝ) : ‖(V t p-V t q) j‖ ≤ H*‖p-q‖ :=
    (PiLp.norm_apply_le _ j).trans (hl t)
  have sub {f : ℝ → ℝ} {l : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 l)) :
      Tendsto (fun t => f t - l) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using h.sub_const l
  have lim := ((((selection_mul (g := fun t => V t q 0) (fun t => hv t) (sub (c 1 0 0))).add
    (selection_mul (d 0) (sub (c 0 1 0)))).add
    (selection_mul (d 1) (sub (c 0 0 1)))).const_mul (w q)).add (selection_mul hg (sub k))
  simp only [zero_add, mul_zero, Function.comp_apply, triple] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,hpath] with t h₁ h₂
  change _ = F t - _
  rw [(hr t h₁ h₂).2]
  let Y := shift X (V t) (r t)
  have hy : Chart ε R m Y := h₂ _ (Ioo_subset_Icc_self (hr t h₁ h₂).1)
  have hys : 0 < 1+ε*Y q 0 := lt_of_lt_of_le (by norm_num) (hy.radii q hq).1
  have hyr : 0 < 1+ε*Y q 0+ε*(Y p-Y q) 0 := by
    rw [PiLp.sub_apply]
    linarith [(hy.radii p hp).1]
  have hyd : 0 < (Y p-Y q) 0 ^ 2 + (Y p-Y q) 1 ^ 2 := by
    rw [← coords]
    exact sq_pos_of_pos ((mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le
      (hy.stretch p hp q hq))
  simp only [G, dkernel, kernel, linearResponse]
  rw [pair_linear (v := V t q 0) hys hyr he hyd]
  unfold Y
  ring
end Dust.Finite
#print axioms Dust.Finite.pair_taylor
