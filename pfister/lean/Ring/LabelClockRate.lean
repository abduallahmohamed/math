import Ring.LabelPositive
import Ring.PatchPhysical
import Ring.PatchInverse
import Ring.TubeAssembly

noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

variable {s r ε : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {Y : XY → XY} {δ L : E → ℝ}

theorem label_clock_rate {hs : 3/2 < s} {R : E → XY → ℝ} {V : E → XY → XY}
    {H : E → XY → Tensor} (hr : 4 ≤ r) (he : ε ∈ Ioc 0 (1/24)) (hy : BaselineChart Y)
    (hd : ContDiffAt ℝ ∞ δ x) (hl : ContDiffAt ℝ ∞ L x) (h0 : δ x = 0)
    (hR : LabelPatch hs r x ε Y R) (hc : ContDiff ℝ ∞ (R x))
    (hp : ∀ a, rad a ≤ 3 → 0 < R x a)
    (h1 : LabelPatch hs r x ε Y (fun y p => (V y p).1))
    (h2 : LabelPatch hs r x ε Y (fun y p => (V y p).2))
    (hH : ∀ i j, LabelPatch hs r x ε Y (fun y p => H y p i j)) :
    LabelPatch hs r x ε Y (fun y p => rateAt (δ y) (R y p) (L y) (V y p) (H y p)) ∧
    ∀ i j, LabelPatch hs r x ε Y (fun y p => (RelMotion.perturbed (δ y) (H y p))⁻¹ i j) := by
  obtain ⟨T,hT,hpos,hi,hTr⟩ := hR.positive_extension hr he hy hc hp
  obtain ⟨U,hU,hU'⟩ := h1
  obtain ⟨W,hW,hW'⟩ := h2
  choose A hA using hH
  let v := fun y p => (U y p,W y p)
  let G : E → Space → Tensor := fun y p i j => A i j y p
  have hr' : 1 ≤ r := by linarith
  obtain ⟨ha,hc',hD,hg⟩ := patch_coefficients (V := v) (H := G) hr' hd hT hU hW
    (fun i j => (hA i j).1)
  have hci : LocalPatch hs 0 r x (fun _ p => (coeffC (δ x) (T x p) (G x p))⁻¹) := by
    simp only [h0,coeffC_zero,← inv_pow]
    exact hi.sq
  obtain ⟨_,hrate⟩ := patch_clock hr' hd hl h0 ha hc' hD (by simp [h0])
    (by intro p; simpa [h0] using sq_pos_of_pos (hpos p)) hci
  have hinv := patch_inverse (G := fun y p => RelMotion.perturbed (δ y) (G y p)) hr' hg
    (by intro p; rw [h0,perturbed_zero,flat_det])
  have hG : ∀ᶠ y in 𝓝 x, ∀ p, rad (tubeLabel ε Y p) ≤ 2 → G y p = H y (tubeLabel ε Y p) := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => (hA i j).2] with y hy'
    intro p hp'
    exact Matrix.ext fun i j => hy' i j p hp'
  constructor
  · refine ⟨fun y p => rateAt (δ y) (T y p) (L y) (v y p) (G y p),hrate,?_⟩
    filter_upwards [hTr,hU',hW',hG] with y hyT hyU hyW hyG
    intro p h
    have hv : v y p = V y (tubeLabel ε Y p) := Prod.ext (hyU p h) (hyW p h)
    rw [hyT p h,hv,hyG p h]
  · intro i j
    refine ⟨_,hinv i j,?_⟩
    filter_upwards [hG] with y hyG
    intro p h
    rw [hyG p h]

end Dust.Spectral.Spatial
