import Ring.TubeSymmetry
import Ring.TraceInteger
import Ring.TubeField
import Ring.WeightedCertificate

noncomputable section
open Dust.Finite Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 600000
variable {s ε r : ℝ} {hs : 3/2 < s-1}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The field inversion supplies both the source law and convergence of the source.
Only the motion law and regularity need to hold along a sequence on the chosen curve. -/
theorem tube_curve_certificate {x : E} {u : E → Motion hs} {W : E → XY → XY}
    {δ t : E → ℝ} (hr : 8 ≤ r) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (W x)) (hu : LocalMotion hs r x u) (hw : TubeLabels hs x u ε W)
    (hd : ContDiffAt ℝ ∞ δ x) (h0 : δ x = 0)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (t y / ε)) x)
    (hn : ∃ n : ℕ, s = n) (hg : LabelGeometry hs r x ε W)
    {a : SourceArray hs r} (ha : branchMetric hs r 0 a = sourceLimit ε (W x))
    (hcurve : ∀ φ : E → SourceArray hs r, φ x = a → ContDiffAt ℝ ∞ φ x →
      (∀ᶠ y in 𝓝 x, SourceLaw (δ y) ε (t y) (W y) (branchMetric hs r (u y) (φ y))) →
      ∃ γ : ℝ → E, γ 0 = x ∧ ContinuousAt γ 0 ∧
        ∃ᶠ d in 𝓝[>] (0:ℝ), let y := γ d
          let B := branchMetric hs r (u y) (φ y)
          δ y = d ∧ SourceRegular (t y) (W y) B ∧ MotionLaw d ε (t y) (W y) (poissonMetric B)) :
    StationaryDustTorus := by
  obtain ⟨φ,hφ,hφd,hsrc⟩ := tube_field_solution hr he hy hu hw hd h0 hl (meridian_trace_integer hn he hy) hg ha
  obtain ⟨γ,hγ,hγc,hm⟩ := hcurve φ hφ hφd hsrc
  have hpath : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    rw [← hγ]
    exact hγc.tendsto.mono_left nhdsWithin_le_nhds
  refine weighted_certificate (r := r) (u := u ∘ γ) (b := φ ∘ γ) (Y := W ∘ γ) (t := t ∘ γ)
    hs he hy ?_ ?_ ?_ ?_
  · exact (show Tendsto u (𝓝 x) (𝓝 0) from hu.2.1 ▸ hu.1.continuousAt.tendsto).comp hpath
  · rw [Function.comp_apply,hγ]
    exact hφd.continuousAt.tendsto.comp hpath
  · rw [Function.comp_apply,hγ,hφ]
    exact ha
  apply (hm.and_eventually (hpath.eventually hsrc)).mono
  rintro d ⟨⟨heq,hreg,hmot⟩,hsol⟩
  change δ (γ d) = d at heq
  rw [heq] at hsol
  exact ⟨hreg,hmot,hsol⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {z : E} {v : ℝ × E → Motion hs} {Y : ℝ × E → XY → XY} {τ : ℝ × E → ℝ}
  {N : E → F}

/-- The motion residual after eliminating the field. Its zero-strength slice is
Newtonian. The regularity and reflection obligations concern positive zeros only. -/
def TubeReduction (ε : ℝ) (z : E) (N : E → F) (Y : ℝ × E → XY → XY)
    (τ : ℝ × E → ℝ) (B : ℝ × E → Metric) : Prop :=
  ∃ M : ℝ × E → F, ContDiffAt ℝ ∞ M (0,z) ∧ (∀ᶠ w in 𝓝 z, M (0,w) = N w) ∧
    ∀ᶠ p in 𝓝 ((0:ℝ),z), 0 < p.1 → M p = 0 →
      BaselineChart (Y p) ∧ (∀ q, Y p (verticalFlip q) = verticalFlip (Y p q)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => poissonMetric (B p) x i j)) ∧
      MotionLaw p.1 ε (τ p) (Y p) (poissonMetric (B p))

theorem TubeReduction.curve {B : ℝ × E → Metric}
    (h : TubeReduction ε z N Y τ B) (hcB : ∀ᶠ y in 𝓝 ((0:ℝ),z), ClassicalSource (B y))
    (he : 0 < ε)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) (0,z)) (hp : 0 < τ (0,z))
    (hz : N z = 0) (hi : (fderiv ℝ N z).IsInvertible) :
    ∃ γ : ℝ → ℝ × E, γ 0 = (0,z) ∧ ContinuousAt γ 0 ∧
      ∃ᶠ d in 𝓝[>] (0:ℝ), let y := γ d
        y.1 = d ∧ SourceRegular (τ y) (Y y) (B y) ∧
        MotionLaw d ε (τ y) (Y y) (poissonMetric (B y)) := by
  obtain ⟨M,hd,hN,hgood⟩ := h
  obtain ⟨ψ,hψ,hψd,hsol,_⟩ := Inversion.motion_branch hd hN hz hi
  let γ := fun d => (d,ψ d)
  have hg : γ 0 = (0,z) := by simp [γ,hψ]
  have hc : ContinuousAt γ 0 := continuousAt_id.prodMk hψd.continuousAt
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 (0,z)) := by
    rw [← hg]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hspin : ∀ᶠ p in 𝓝 ((0:ℝ),z), 0 < τ p := by
    filter_upwards [hl.continuousAt.tendsto.eventually
      (lt_mem_nhds (Real.sqrt_pos.2 (div_pos hp he)))] with p hpos
    exact (div_pos_iff_of_pos_right he).mp (Real.sqrt_pos.mp hpos)
  refine ⟨γ,hg,hc,Eventually.frequently ?_⟩
  filter_upwards [ht.eventually hgood, ht.eventually hcB, ht.eventually hspin, self_mem_nhdsWithin,
    hsol.filter_mono nhdsWithin_le_nhds] with d hgood' hclass hpos hd' hroot
  obtain ⟨hb,hf,hu,hm⟩ := hgood' hd' hroot
  exact ⟨rfl,⟨hpos,hb,hf,hu,hclass.1.1,hclass.1.2⟩,hm⟩

/-- Once the motion reduction is available, both implicit inversions, the
positive curve and the weighted limits follow. -/
theorem tube_certificate (hr : 8 ≤ r) (he : ε ∈ Ioc (0:ℝ) (1/24))
    (hy : BaselineChart (Y (0,z))) (hu : LocalMotion hs r (0,z) v)
    (hw : TubeLabels hs (0,z) v ε Y)
    (hl : ContDiffAt ℝ ∞ (fun y => Real.sqrt (τ y / ε)) (0,z)) (hp : 0 < τ (0,z))
    (hn : ∃ n : ℕ, s = n) (hg : LabelGeometry hs r (0,z) ε Y)
    {a : SourceArray hs r} (ha : branchMetric hs r 0 a = sourceLimit ε (Y (0,z)))
    (hz : N z = 0) (hi : (fderiv ℝ N z).IsInvertible)
    (hred : ∀ φ : ℝ × E → SourceArray hs r, φ (0,z) = a → ContDiffAt ℝ ∞ φ (0,z) →
        (∀ᶠ y in 𝓝 ((0:ℝ),z), SourceLaw y.1 ε (τ y) (Y y) (branchMetric hs r (v y) (φ y))) →
        (∀ᶠ y in 𝓝 ((0:ℝ),z), ClassicalSource (branchMetric hs r (v y) (φ y))) →
        TubeReduction ε z N Y τ (fun y => branchMetric hs r (v y) (φ y))) :
    StationaryDustTorus := by
  apply tube_curve_certificate (δ := Prod.fst) (t := τ) hr he hy hu hw
    contDiffAt_fst rfl hl hn hg ha
  intro φ hφ hd hsrc
  have hc := tube_classical (δ := Prod.fst) (t := τ) hr he hy hu hw contDiffAt_fst rfl
    hl hn hg ha hφ hd.continuousAt hsrc
  exact (hred φ hφ hd hsrc hc).curve hc he.1 hl hp hz hi

end Dust.Spectral.Spatial
