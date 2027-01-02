import Ring.JointVariation
import Ring.UniformForce
import Ring.LinearResponse
import Ring.ResponseBound

noncomputable section
open MeasureTheory Real Metric Set Filter Topology
namespace Dust.Finite
open Dust.Force

def logResponse (a b : ℝ) (X : Plane → Plane) (w : Plane → ℝ)
    (V : Plane → Plane) (g : Plane → ℝ) : DiskKernel :=
  fun p q => project a b (logVariation w X V p q) + projectedLog a b X g p q

variable {R B m W H a b : ℝ}

theorem logResponse_meas {X V : Plane → Plane} {w g : Plane → ℝ}
    (hx : Measurable X) (hw : Measurable w) (hv : Measurable V) (hg : Measurable g) :
    StronglyMeasurable (Function.uncurry (logResponse a b X w V g)) :=
  ((project a b).continuous.comp_stronglyMeasurable (logVariation_measurable hw hx hv)).add
    ((project a b).continuous.comp_stronglyMeasurable (logKernel_measurable hg hx))

theorem selected_response (hab : a^2+b^2≤1) (hm : 0<m) (hW : 0≤W) (hH : 0<H)
    (f : ℝ → Perturbation R B m W H) {g : ℝ → Plane → ℝ}
    {p q : Plane} (hp : p ∈ ball 0 R) (hq : q ∈ ball 0 R) (hn : q ≠ p)
    (hgb : ∀ ε, ‖g ε q‖ ≤ W) :
    Tendsto (fun ε => linearResponse ε a b (f ε).X (f ε).d.w (f ε).d.V (g ε) p q -
      logResponse a b (f ε).X (f ε).d.w (f ε).d.V (g ε) p q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (selected_variation f hp hq hn hm hH hab).add
    (kernel_selected_limit (X := fun ε => (f ε).X) (w := g)
      (a := fun _ => a) (b := fun _ => b) hn hm hW (fun _ => hab)
      (fun ε => (f ε).bound p hp) (fun ε => (f ε).bound q hq)
      hgb (fun ε => (f ε).stretch p hp q hq))
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, common_radii (R := R) (B := B)
    (m := m) (W := W) (L := H)] with ε he hr
  have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le
    ((f ε).stretch p hp q hq)
  rw [linearResponse_eq he (lt_of_lt_of_le (by norm_num) (hr (f ε) q hq).1)
    (lt_of_lt_of_le (by norm_num) (hr (f ε) p hp).1) hd, logResponse]
  ring

theorem finite_response_bound (hab : a^2+b^2≤1) (hm : 0<m) (hW : 0≤W) (hH : 0<H) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i : Perturbation R B m W H, ∀ g : Plane → ℝ,
      (∀ q ∈ ball 0 R, ‖g q‖ ≤ W) → BoundedDisk R (W*(92*π*H)/m + W*(2*π)/m)
        (linearResponse ε a b i.X i.d.w i.d.V g) := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hi.eventually (ge_mem_nhds zero_lt_one),
    common_radii (R := R) (B := B) (m := m) (W := W) (L := H)] with ε he he' h
  intro i g hg p hp q hq hn
  have hs := i.stretch p hp q hq
  have hd := (mul_pos hm (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))).trans_le hs
  have h1 := h i p hp
  have h2 := h i q hq
  rw [linearResponse_eq he (lt_of_lt_of_le (by norm_num) h2.1)
    (lt_of_lt_of_le (by norm_num) h1.1) hd, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (dkernel_bound he he' hab hm hH hW hn (i.d.wb q hq) h1 h2 hs (i.d.vb q hq) (i.d.vel p hp q hq))
    (kernel_bound he hab hm hW hn (hg q hq) h1.1 h2.1 hs))

theorem logResponse_bound (hab : a^2+b^2≤1) (hm : 0<m) (hW : 0≤W) (hH : 0<H)
    (i : Perturbation R B m W H) {g : Plane → ℝ} (hgb : ∀ q ∈ ball 0 R, ‖g q‖ ≤ W) :
    BoundedDisk R (W*(92*π*H)/m + W*(2*π)/m) (logResponse a b i.X i.d.w i.d.V g) := by
  intro p hp q hq hn
  have h : Tendsto (fun ε => linearResponse ε a b i.X i.d.w i.d.V g p q)
      (𝓝[>] (0:ℝ)) (𝓝 (logResponse a b i.X i.d.w i.d.V g p q)) := by
    simpa using (selected_response hab hm hW hH (fun _ => i) (g := fun _ => g)
      hp hq hn (fun _ => hgb q hq)).add_const (logResponse a b i.X i.d.w i.d.V g p q)
  exact le_of_tendsto h.norm ((finite_response_bound (R := R) (B := B) hab hm hW hH).mono
    fun _ he => he i g hgb p hp q hq hn)

theorem logResponse_memLp (hab : a^2+b^2≤1) (hm : 0<m) (hW : 0≤W) (hH : 0<H)
    (i : Perturbation R B m W H) {g : Plane → ℝ} (hg : Measurable g)
    (hgb : ∀ q ∈ ball 0 R, ‖g q‖ ≤ W) :
    MemLp (fun p => ∫ q in ball 0 R, logResponse a b i.X i.d.w i.d.V g p q) 2 (diskMeasure R) :=
  dominated_force_L2 (logResponse_meas i.hx i.d.hw i.d.hv hg) (by positivity)
    (logResponse_bound hab hm hW hH i hgb)

theorem thin_response (hab : a^2+b^2≤1) (hm : 0<m) (hW : 0≤W) (hH : 0<H)
    {η : ℝ} (hη : 0<η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i : Perturbation R B m W H, ∀ g : Plane → ℝ,
      Measurable g → (∀ q ∈ ball 0 R, ‖g q‖ ≤ W) →
      squaredError R (linearResponse ε a b i.X i.d.w i.d.V g)
        (logResponse a b i.X i.d.w i.d.V g) < η := by
  let I := Perturbation R B m W H ×
    {g : Plane → ℝ // Measurable g ∧ ∀ q ∈ ball 0 R, ‖g q‖ ≤ W}
  let K (ε : ℝ) (j : I) := linearResponse ε a b j.1.X j.1.d.w j.1.d.V j.2.val
  let J (j : I) := logResponse a b j.1.X j.1.d.w j.1.d.V j.2.val
  have h := uniform_integral (R := R) (K := K) (J := J)
    (C := W*(92*π*H)/m + W*(2*π)/m) (by positivity)
    (fun _ j => linearResponse_meas j.1.hx j.1.d.hw j.1.d.hv j.2.property.1)
    (fun j => logResponse_meas j.1.hx j.1.d.hw j.1.d.hv j.2.property.1)
    ((finite_response_bound (R := R) (B := B) hab hm hW hH).mono
      fun _ he j => he j.1 j.2.val j.2.property.2)
    (fun f _ hp q hq hn => selected_response hab hm hW hH (fun ε => (f ε).1)
      (g := fun ε => (f ε).2.val) hp hq hn (fun ε => (f ε).2.property.2 q hq)) hη
  exact h.mono fun _ he i g hg hgb => (he (i, ⟨g,hg,hgb⟩)).2

end Dust.Finite
#print axioms Dust.Finite.thin_response
#print axioms Dust.Finite.logResponse_memLp
