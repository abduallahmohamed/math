import Ring.FieldC1
import Ring.ThinDomain
import Ring.UniformForce

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e R m W H a b : ℝ} (x : Base e R m W) (f : Family P R H W)

def diskField (R : ℝ) (K : DiskKernel) : Lp ℝ 2 (diskMeasure R) := by
  classical
  let u := fun p => ∫ q in ball 0 R, K p q
  exact if h : MemLp u 2 (diskMeasure R) then h.toLp _ else 0

def ringField (a b ε : ℝ) (y : P) :=
  diskField R (kernel ε a b (x.X + f.V y) (x.w + f.g y))

def flatField (a b : ℝ) (y : P) :=
  diskField R (projectedLog a b (x.X + f.V y) (x.w + f.g y))

lemma log_representative {X : Plane → Plane} {w : Plane → ℝ}
    (hx : Measurable X) (hw : Measurable w) (hm : 0 < m) (hW : 0 ≤ W)
    (hb : ∀ q ∈ ball 0 R, ‖w q‖ ≤ W)
    (hs : ∀ p ∈ ball 0 R, ∀ q ∈ ball 0 R, m*‖p-q‖ ≤ ‖X p-X q‖) :
    ∀ᵐ p ∂diskMeasure R, diskField R (projectedLog a b X w) p =
      ∫ q in ball 0 R, projectedLog a b X w p q := by
  have bd : BoundedDisk R (‖project a b‖ * (W/m)) (projectedLog a b X w) := by
    intro p hp q hq hn
    rw [mul_assoc]
    exact ((project a b).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (log_bound (hb q hq) hm (hs p hp q hq) hn) (norm_nonneg _))
  have meas : StronglyMeasurable (Function.uncurry (projectedLog a b X w)) :=
    (project a b).continuous.comp_stronglyMeasurable (logKernel_measurable hw hx)
  have h := dominated_force_L2 meas (by positivity) bd
  unfold diskField
  dsimp only
  rw [dite_eq_left h]
  exact h.coeFn_toLp


variable (B : ℝ)

theorem common_fields (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W)
    (hb : ∀ p ∈ ball 0 R, ‖x.X p‖ ≤ B) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ContDiffOn ℝ 1 (ringField x f a b ε) (interior (thinDomain x f B)) ∧
      ∀ y ∈ thinDomain x f B,
      (∀ᵐ p ∂diskMeasure R, ringField x f a b ε y p =
        ∫ q in ball 0 R, kernel ε a b (x.X+f.V y) (x.w+f.g y) p q) ∧
      (∀ v, ∀ᵐ p ∂diskMeasure R, fderiv ℝ (ringField x f a b ε) y v p =
        ∫ q in ball 0 R, linearResponse ε a b (x.X+f.V y) (x.w+f.g y) (f.V v) (f.g v) p q) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hi.eventually (ge_mem_nhds zero_lt_one),
    thin_radii (B := B+H)] with ε he he' hr
  let u : Base ε R m W := ⟨x.X,x.w,x.hx,x.hw,x.wb,
    fun p hp => hr _ ((hb p hp).trans (le_add_of_nonneg_right hH.le)), x.stretch⟩
  have hz (y : P) (hy : y ∈ thinDomain x f B) : y ∈ admissible u f := by
    refine ⟨m/2, half_pos hm, ⟨x.X+f.V y, x.w+f.g y, x.hx.add (f.hv y), x.hw.add (f.hg y),
      hy.2.1, fun p hp => hr _ (hy.1 p hp), ?_⟩, rfl, rfl⟩
    rw [show 2 * (m/2) = m by ring]
    exact hy.2.2
  constructor
  · exact (field_c1 u f he he' hab hH hW).mono (interior_mono (fun y hy => hz y hy))
  intro y hy
  obtain ⟨d,hd,z,hz',hw⟩ := hz y hy
  have h := field_at u f y z hz' hw he he' hab hd hH hW
  exact ⟨h.2.2,h.2.1⟩
end Dust.Finite
