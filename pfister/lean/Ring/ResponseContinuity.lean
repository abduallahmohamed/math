import Ring.FiniteTaylor

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

/-- At a separated pair both the change of base and the test direction can
vary arbitrarily in the common class of bounded steps. -/
theorem response_continuity {ε R m W H a b : ℝ} {p q : Plane}
    (x : Base ε R m W) (u v : ℝ → Step R H W) (he : 0<ε) (hm : 0<m)
    (hp : p ∈ ball 0 R) (hq : q ∈ ball 0 R) (hn : q ≠ p) :
    Tendsto (fun t => linearResponse ε a b (shift x.X (u t).V t) (shiftW x.w (u t).g t)
      (v t).V (v t).g p q - linearResponse ε a b x.X x.w (v t).V (v t).g p q)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc := x.chart hm
  have hs : 0 < 1+ε*x.X q 0 := lt_of_lt_of_le (by norm_num) (hc.radii q hq).1
  have ht : 0 < 1+ε*x.X q 0+ε*(x.X p-x.X q) 0 := by
    rw [PiLp.sub_apply]
    linarith [(hc.radii p hp).1]
  have hd : 0 < (x.X p-x.X q) 0 ^ 2 + (x.X p-x.X q) 1 ^ 2 := by
    rw [← coords]
    exact sq_pos_of_pos ((mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le
      (hc.stretch p hp q hq))
  have loc := triple_limit (ε := ε) (X := x.X) (V := fun t => (u t).V) hi
    (fun t => (u t).vb q hq) (fun t => (u t).lip p hp q hq)
  have weight : Tendsto (fun t => shiftW x.w (u t).g t q) (𝓝[>] (0:ℝ)) (𝓝 (x.w q)) := by
    have h := (selection_mul (g := fun t => (u t).g q) (fun t => (u t).gb q hq) hi).const_add (x.w q)
    simpa only [shiftW, smul_eq_mul, add_zero, mul_comm] using h
  have c (i j k : ℝ) := weight.mul ((diff_continuousAt (a := a) (b := b) (v := i) (u := j)
    (w := k) he hs ht hd).tendsto.comp loc)
  have k := (force_continuousAt (a := a) (b := b) he hs ht hd).tendsto.comp loc
  have d (j : Fin 2) (t : ℝ) : ‖((v t).V p-(v t).V q) j‖ ≤ H*‖p-q‖ :=
    (PiLp.norm_apply_le _ j).trans ((v t).lip p hp q hq)
  have sub {f : ℝ → ℝ} {l : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 l)) :
      Tendsto (fun t => f t - l) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using h.sub_const l
  have lim := (((selection_mul (g := fun t => (v t).V q 0)
    (fun t => (v t).vb q hq) (sub (c 1 0 0))).add
    (selection_mul (d 0) (sub (c 0 1 0)))).add
    (selection_mul (d 1) (sub (c 0 0 1)))).add
    (selection_mul (g := fun t => (v t).g q) (fun t => (v t).gb q hq) (sub k))
  simp only [zero_add, Function.comp_apply, triple] at lim
  apply lim.congr'
  filter_upwards with t
  simp only [kernel, linearResponse]
  ring
end Dust.Finite
#print axioms Dust.Finite.response_continuity
