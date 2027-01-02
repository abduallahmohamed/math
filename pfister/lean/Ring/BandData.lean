import Ring.MaskMass
import Ring.BandContinuity
import Ring.PlaneOrders
import Ring.CompactLimit

open Dust.Finite Set Filter Topology MeasureTheory Real Metric
open scoped ContDiff SchwartzMap Laplacian
noncomputable section
namespace Dust.Spectral

structure BandData (M : ℝ) where
  u : XY → XY
  s : Set XY
  w : XY → ℝ
  hy : Measurable (fun i : s => deform u i)
  hs : ∀ i ∈ s, deform u i ∈ closedRegion 2
  hm : MeasurableSet s
  hi : IntegrableOn w s
  pos : (bandMass u s w).real (closedRegion 2) ≤ M
  neg : (bandMass u s (-w)).real (closedRegion 2) ≤ M

def GoodProfile (U : XY → Scalar) :=
  ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ (profile U) p

namespace BandData
variable {M t : ℝ} {n : ℕ} (d : BandData M) {U : XY → Scalar}

def value (U : XY → Scalar) := fun x => bandMask x * signedField d.u d.s d.w U x

lemma smooth (h : GoodProfile U) : ContDiff ℝ ∞ (d.value U) := by
  have ha := label_finite (w := posWeight d.w) d.hm (Integrable.pos_part d.hi)
  have hb := label_finite (w := posWeight (-d.w)) d.hm (Integrable.pos_part d.hi.neg)
  have : IsFiniteMeasure (bandMass d.u d.s d.w) := by unfold bandMass; infer_instance
  have : IsFiniteMeasure (bandMass d.u d.s (-d.w)) := by unfold bandMass; infer_instance
  unfold value
  rw [avg_signed d.w d.hy d.hs h]
  exact (avg_smooth h _).sub (avg_smooth h _)

lemma outside (U : XY → Scalar) (p : Plane) (hp : 3 < ‖p‖) : d.value U (xy p) = 0 := by
  have h : 9 - ((xy p).1^2+(xy p).2^2) ≤ 0 := by rw [xy_norm_sq]; nlinarith
  simp [value,bandMask,smoothTransition.zero_of_nonpos h]

def test (h : GoodProfile U) : 𝓢(Plane,ℂ) :=
  let g := fun p : Plane => (↑(d.value U (xy p)) : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp ((d.smooth h).comp xy.contDiff)
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 3)
    intro p hp
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    exact hp (by simp [g,d.outside U p hn])
  hc.toSchwartzMap hg

lemma test_rep (ht : 1 < t) (hn : t ≤ 2*n) (h : GoodProfile U)
    (hfix : ∀ p, fderiv ℝ diskCutoff p ≠ 0 → d.u p = 0) :
    BandRep ht d.u (signedField d.u d.s d.w U) (bandCoordinate hn (d.test h)) := by
  intro p hp
  rw [bandCoordinate_apply ht]
  change (↑(d.value U (xy p)) : ℂ) = _
  simp [value, bandMask_one hp, deform, hfix _ hp]

end BandData

lemma bandCoordinate_sub {t : ℝ} {n : ℕ} (hn : t ≤ 2*n) (f g : 𝓢(Plane,ℂ)) :
    bandCoordinate hn (f-g) = bandCoordinate hn f - bandCoordinate hn g := by
  have hl (a b : 𝓢(Plane,ℂ)) : Δ (a-b) = Δ a - Δ b :=
    map_sub (LineDeriv.laplacianCLM ℝ Plane 𝓢(Plane,ℂ)) a b
  have h : ∀ k : ℕ, raiseBand^[k] (f-g) = raiseBand^[k] f - raiseBand^[k] g := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ih, raiseBand, hl, smul_sub]
      abel
  unfold bandCoordinate
  rw [h]
  exact map_sub ((bandLift hn).comp (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure Plane))) _ _
end Dust.Spectral
