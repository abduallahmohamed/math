import Ring.MaskField
import Ring.SignedSource

open Dust.Finite Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace Dust.Spectral

def profile (U : XY → Scalar) := masked (fun r => sample id U r.2 r.1)
def flatPart (a b : ℝ) (_ : XY) : Scalar := fun x z => (a*x+b*z)/(x^2+z^2)

lemma avg_smooth {f : XY × XY → ℝ}
    (hf : ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ f p)
    (μ : Measure XY) [IsFiniteMeasure μ] : ContDiff ℝ ∞ (avgField μ f) := by
  apply contDiffOn_univ.mp
  exact ContDiffOn.parametric_integral (f := fun x y => f (x,y)) (n := ⊤)
    isOpen_univ (compact_closedRegion 2) Subset.rfl
    (fun p hp => (hf p hp.2).contDiffWithinAt) (measure_ne_top μ _)

theorem avg_physical {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {Y : α → XY} (hY : Measurable Y) (hs : ∀ i, Y i ∈ closedRegion 2)
    {U : XY → Scalar} (hf : ∀ p : XY × XY, p.2 ∈ closedRegion 2 →
      ContDiffAt ℝ ∞ (profile U) p) :
    avgField (μ.map Y) (profile U) = fun x => bandMask x * physical μ Y U x := by
  funext x
  have ht : ∀ᵐ y ∂μ.map Y, y ∈ closedRegion 2 :=
    (ae_map_iff hY.aemeasurable (measurableSet_closedRegion 2)).mpr (ae_of_all _ hs)
  have hr := Measure.restrict_eq_self_of_ae_mem ht
  have hc : ContinuousOn (fun y => profile U (x,y)) (closedRegion 2) := by
    intro y hy
    exact ((hf (x,y) hy).continuousAt.comp (f := fun z : XY => (x,z))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hm := hc.aestronglyMeasurable (μ := μ.map Y) (measurableSet_closedRegion 2)
  rw [hr] at hm
  unfold avgField physical
  rw [hr, integral_map hY.aemeasurable hm, ← integral_const_mul]
  rfl

def bandMass (u : XY → XY) (s : Set XY) (w : XY → ℝ) :=
  (labelMass s (posWeight w)).map (fun i : s => deform u i)

theorem avg_signed {u : XY → XY} {s : Set XY} (w : XY → ℝ)
    (hY : Measurable (fun i : s => deform u i)) (hs : ∀ i ∈ s, deform u i ∈ closedRegion 2)
    {U : XY → Scalar} (hf : ∀ p : XY × XY, p.2 ∈ closedRegion 2 →
      ContDiffAt ℝ ∞ (profile U) p) :
    (fun x => bandMask x * signedField u s w U x) =
    avgField (bandMass u s w) (profile U) - avgField (bandMass u s (-w)) (profile U) := by
  unfold bandMass
  rw [avg_physical _ hY (fun i => hs i i.property) hf,
      avg_physical _ hY (fun i => hs i i.property) hf]
  ext x
  simp [signedField,mul_sub]

theorem signed_orders {a b : ℝ} (hu : a^2+b^2 ≤ 1) (n : ℕ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ (u : XY → XY) (s : Set XY) (w : XY → ℝ),
      Measurable (fun i : s => deform u i) → (∀ i ∈ s, deform u i ∈ closedRegion 2) →
      MeasurableSet s → IntegrableOn w s →
      (bandMass u s w).real (closedRegion 2) ≤ M →
      (bandMass u s (-w)).real (closedRegion 2) ≤ M →
      ∀ x : XY,
      ‖iteratedFDeriv ℝ n (fun p => bandMask p * signedField u s w (radialPart e a b) p) x -
        iteratedFDeriv ℝ n (fun p => bandMask p * signedField u s w (flatPart a b) p) x‖ < δ := by
  filter_upwards [field_orders hu n hM (half_pos hδ), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))]
    with e he he0 he1
  intro u s w hy hs hm hi h₁ h₂ x
  have ha := label_finite (w := posWeight w) hm (Integrable.pos_part hi)
  have hb := label_finite (w := posWeight (-w)) hm (Integrable.pos_part hi.neg)
  have : IsFiniteMeasure (bandMass u s w) := by unfold bandMass; infer_instance
  have : IsFiniteMeasure (bandMass u s (-w)) := by unfold bandMass; infer_instance
  have fr : ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ (profile (radialPart e a b)) p :=
    fun _ hp => masked_radial a b he0 he1.le hp
  have ff : ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ (profile (flatPart a b)) p :=
    fun _ hp => masked_flat a b hp
  rw [avg_signed w hy hs fr, avg_signed w hy hs ff,
    iteratedFDeriv_sub (avg_smooth fr _ |>.of_le (by simp)) (avg_smooth fr _ |>.of_le (by simp)),
    iteratedFDeriv_sub (avg_smooth ff _ |>.of_le (by simp)) (avg_smooth ff _ |>.of_le (by simp)),
    Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  exact (add_lt_add (he _ h₁ x) (he _ h₂ x)).trans_eq (add_halves δ)

end Dust.Spectral
