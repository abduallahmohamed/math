import Ring.FiniteFrechet

noncomputable section
open Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e R m W H : ℝ} (x : Base e R m W) (f : Family P R H W) (B : ℝ)

/-- A common domain of parameters for varying thickness. -/
def thinDomain : Set P := {y |
  (∀ p ∈ ball 0 R, ‖(x.X+f.V y) p‖ ≤ B+H) ∧
  (∀ q ∈ ball 0 R, ‖(x.w+f.g y) q‖ ≤ W+W) ∧
  (∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m*‖p-q‖ ≤ ‖(x.X+f.V y) p-(x.X+f.V y) q‖)}

theorem thinDomain_nhds (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W)
    (hb : ∀ p ∈ ball 0 R, ‖x.X p‖ ≤ B)
    (hv : ∀ v : P, ‖v‖ ≤ 1 → ∀ p ∈ ball 0 R, ‖f.V v p‖ ≤ H) :
    thinDomain x f B ∈ 𝓝 (0:P) := by
  change ∀ᶠ y in 𝓝 (0:P), y ∈ thinDomain x f B
  apply normalized_eventually
  · simp only [thinDomain, mem_ofPred_eq, map_zero, add_zero]
    exact ⟨fun p hp => (hb p hp).trans (le_add_of_nonneg_right hH.le),
      fun q hq => (x.wb q hq).trans (le_add_of_nonneg_right hW), (x.chart hm).stretch⟩
  filter_upwards [small_steps hm hH] with t ht
  intro v h
  simp only [thinDomain, mem_ofPred_eq, map_smul, Pi.add_apply, Pi.smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine (norm_add_le _ _).trans (add_le_add (hb p hp) ?_)
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.1).trans (hv v h p hp)
  · intro q hq
    refine (norm_add_le _ _).trans (add_le_add (x.wb q hq) ?_)
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.1).trans (f.gb v h q hq)
  · intro p hp q hq
    rw [add_sub_add_comm, ← smul_sub]
    have hs : t * H ≤ m := (le_div_iff₀ hH).mp (le_min_iff.mp ht.2.2).2
    have hd := norm_sub_norm_le (x.X p-x.X q) (-(t • (f.V v p-f.V v q)))
    rw [norm_neg, sub_neg_eq_add, norm_smul, Real.norm_of_nonneg ht.1.le] at hd
    linarith only [hd, x.stretch p hp q hq,
      mul_le_mul_of_nonneg_left (f.lip v h p hp q hq) ht.1.le,
      mul_le_mul_of_nonneg_right hs (norm_nonneg (p-q))]

theorem thin_radii {B : ℝ} :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ z : Plane, ‖z‖ ≤ B →
      3/4 ≤ 1+ε*z 0 ∧ 1+ε*z 0 ≤ 3/2 := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => ε*B) (𝓝[>] 0) (𝓝 0) := by simpa using hi.mul_const B
  filter_upwards [self_mem_nhdsWithin, ht.eventually (ge_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num))] with ε he hε
  intro z hz
  change 0 < ε at he
  have h : |ε*z 0| ≤ 1/4 := by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le z 0).trans hz) he.le).trans hε
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

end Dust.Finite
#print axioms Dust.Finite.thinDomain_nhds
#print axioms Dust.Finite.thin_radii
