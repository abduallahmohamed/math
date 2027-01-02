import Ring.FieldFamily
import Ring.UniformC1
import Ring.UniformOperator
import Ring.ThinResponse

noncomputable section
open MeasureTheory Real Set Metric Filter Topology
namespace Dust.Finite
open Dust.Force

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e R m W H a b : ℝ} (x : Base e R m W) (f : Family P R H W) (B : ℝ)
  (hab : a^2+b^2 ≤ 1) (hm : 0 < m) (hH : 0 < H) (hW : 0 ≤ W)
  (hb : ∀ p ∈ ball 0 R, ‖x.X p‖ ≤ B)

include hab hm hH hW hb

theorem thin_field :
    TendstoUniformlyOn (ringField x f a b) (flatField x f a b) (𝓝[>] 0) (thinDomain x f B) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have u := uniform_force (ι := thinDomain x f B)
    (X := fun i => x.X + f.V i.val) (w := fun i => x.w + f.g i.val)
    (a := fun _ => a) (b := fun _ => b)
    (fun i => x.hx.add (f.hv i.val)) (fun i => x.hw.add (f.hg i.val))
    hm (add_nonneg hW hW) (fun _ => hab) (B := B+H) (R := R)
    (fun i => i.property.1) (fun i => i.property.2.1) (fun i => i.property.2.2)
    (η := δ^2) (by positivity)
  filter_upwards [u, common_fields x f B hab hm hH hW hb] with ε hu hc
  intro y hy
  have h := (hu ⟨y,hy⟩).2
  have hj : ∀ᵐ p ∂diskMeasure R, flatField x f a b y p =
      ∫ q in ball 0 R, projectedLog a b (x.X + f.V y) (x.w + f.g y) p q :=
    log_representative (x.hx.add (f.hv y)) (x.hw.add (f.hg y)) hm (add_nonneg hW hW)
      hy.2.1 hy.2.2
  rw [squaredError_eq (hc.2 y hy).1 hj] at h
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le h

theorem thin_derivatives :
    ∃ D, TendstoUniformlyOn (fun ε => fderiv ℝ (ringField x f a b ε)) D
        (𝓝[>] (0:ℝ)) (thinDomain x f B) ∧
      ∀ y ∈ thinDomain x f B, ∀ v : P, ‖v‖ ≤ 1 →
        ∀ᵐ p ∂diskMeasure R, D y v p = ∫ q in ball 0 R,
          logResponse a b (x.X+f.V y) (x.w+f.g y) (f.V v) (f.g v) p q := by
  let L := H+H/m
  have hL : 0 < L := by unfold L; positivity
  let step (y : P) (hy : y ∈ thinDomain x f B) (v : P) (hv : ‖v‖ ≤ 1) :
      Perturbation R (B+H) m (W+W) L :=
    ⟨x.X+f.V y, x.hx.add (f.hv y), hy.1, hy.2.2,
      ⟨f.V v, x.w+f.g y, f.hv v, x.hw.add (f.hg y), hy.2.1,
        fun p hp => (f.vb v hv p hp).trans (le_add_of_nonneg_right (by positivity)),
        fun p hp q hq => (f.lip v hv p hp q hq).trans (by
          calc
            _ = H/m * (m*‖p-q‖) := by field_simp
            _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hH.le) (hy.2.2 p hp q hq)
              (by positivity) hL.le)⟩⟩
  have hg (v : P) (hv : ‖v‖ ≤ 1) (q : Plane) (hq : q ∈ ball 0 R) : ‖f.g v q‖ ≤ W+W :=
    (f.gb v hv q hq).trans (le_add_of_nonneg_right hW)
  refine uniform_operator_rep
    (K := fun ε y v => linearResponse ε a b (x.X+f.V y) (x.w+f.g y) (f.V v) (f.g v))
    (J := fun y v => logResponse a b (x.X+f.V y) (x.w+f.g y) (f.V v) (f.g v))
    ((common_fields x f B hab hm hH hW hb).mono fun _ h y hy => (h.2 y hy).2) ?_ ?_
  · intro η hη
    filter_upwards [thin_response (R := R) (B := B+H) hab hm (add_nonneg hW hW) hL hη]
      with ε h
    exact fun y hy v hv => h (step y hy v hv) (f.g v) (f.hg v) (hg v hv)
  exact fun y hy v hv => logResponse_memLp hab hm (add_nonneg hW hW) hL
    (step y hy v hv) (f.hg v) (hg v hv)

/-- C¹ convergence in the parameters into L², uniformly on one open set.
The thickness is the limiting index, not a differentiable parameter. -/
theorem thin_c1 (hv : ∀ v : P, ‖v‖ ≤ 1 → ∀ p ∈ ball 0 R, ‖f.V v p‖ ≤ H) :
    let s := interior (thinDomain x f B)
    0 ∈ s ∧
    (∀ᶠ ε in 𝓝[>] (0:ℝ), ContDiffOn ℝ 1 (ringField x f a b ε) s) ∧
    ContDiffOn ℝ 1 (flatField x f a b) s ∧
    TendstoUniformlyOn (ringField x f a b) (flatField x f a b) (𝓝[>] 0) s ∧
    TendstoUniformlyOn (fun ε => fderiv ℝ (ringField x f a b ε))
      (fderiv ℝ (flatField x f a b)) (𝓝[>] 0) s ∧
    ∀ y ∈ s, ∀ v : P, ‖v‖ ≤ 1 →
      ∀ᵐ p ∂diskMeasure R, fderiv ℝ (flatField x f a b) y v p =
        ∫ q in ball 0 R, logResponse a b (x.X+f.V y) (x.w+f.g y) (f.V v) (f.g v) p q := by
  have h0 := mem_interior_iff_mem_nhds.mpr (thinDomain_nhds x f B hm hH hW hb hv)
  have hc := (common_fields x f B hab hm hH hW hb).mono fun _ h => h.1
  have hu := (thin_field x f B hab hm hH hW hb).mono interior_subset
  obtain ⟨D,hD,hrep⟩ := thin_derivatives x f B hab hm hH hW hb
  have hd := hD.mono interior_subset
  obtain ⟨hcont,heq⟩ := uniform_c1 isOpen_interior hc hu hd
  refine ⟨h0,hc,hcont,hu,hd.congr_right (fun y hy => (heq y hy).symm),?_⟩
  intro y hy
  rw [heq y hy]
  exact hrep y (interior_subset hy)
end Dust.Finite
#print axioms Dust.Finite.thin_c1
