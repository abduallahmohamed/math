import Ring.LocalLapFamily
import Ring.SmallFixedPoint
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I]

def shiftMap (B : ScalarOp) (S : Space × (I → Coeff) → I → Coeff)
    (y : Space × (I → Coeff)) (i : I) : Coeff := B (S y i)

theorem shift_regularity {r : ℝ} {B : ScalarOp} (hB : LapRecovery r B)
    {g : I → Space → ℝ} {p : Space} {f : Space → I → Space → ℝ}
    {S : Space × (I → Coeff) → I → Coeff}
    (hc : ∀ᶠ t in 𝓝 (0:Space), ∀ i, ContDiff ℝ 2 (f t i) ∧
      (∀ x, r ≤ ‖x‖ → f t i x = 0) ∧ ContDiff ℝ 2 (spaceLap (f t i)) ∧
      ∀ x, 4 ≤ radial x → spaceLap (f t i) x = 0)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ t in 𝓝 (0:Space), ∀ i x, radial x ≤ 8 →
      |spaceLap (f t i) x| ≤ η ∧ |spaceLap (spaceLap (f t i)) x| ≤ η)
    (he : ∀ᶠ t in 𝓝 (0:Space), ∀ i, f t i 0 = g i (p+t) - g i p)
    (hs : ContDiffAt ℝ ∞ (shiftMap B S) (0,0))
    (hd : ‖fderiv ℝ (fun x => shiftMap B S (0,x)) 0‖ < 1)
    (hl : ∀ᶠ y in 𝓝 ((0:Space),(0:I → Coeff)),
      (∀ i, LocalRep 4 (y.2 i) (f y.1 i)) →
      ∀ i, LocalRep 2 (S y i) (spaceLap (f y.1 i))) :
    ∀ i, ContDiffAt ℝ ∞ (g i) p := by
  choose a ta ha using fun i => small_lap_family (f:=fun t => f t i) hB
    (hc.mono fun _ h => h i) (fun η hη => (hu η hη).mono fun _ h => h i)
  let z := fun t i => a i t
  have tz : Tendsto z (𝓝 0) (𝓝 0) := tendsto_pi_nhds.mpr ta
  have hz : ∀ᶠ t in 𝓝 0, ∀ i, LocalRep 4 (z t i) (f t i) := eventually_all.mpr ha
  have H : ContDiffAt ℝ ∞ z 0 := by
    apply small_fixed_point hs tz _ hd
    filter_upwards [hc,hz,(tendsto_id.prodMk_nhds tz).eventually hl] with t h h' h''
    funext i
    exact represent_injective 4 (rep_unique (hB _ (h i).1 (h i).2.1 _ (h'' h' i)) (h' i))
  intro i
  let L : Coeff →L[ℝ] ℝ := Complex.reCLM.comp
    ((BoundedContinuousFunction.evalCLM ℝ (WithLp.toLp 2 (0:Space))).comp
      (sobolevEmbed (s:=4) (by norm_num)))
  have h₁ : ContDiffAt ℝ ∞ (fun t => g i (p+t)) 0 := by
    apply ((L.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mp H i)).add
      (contDiffAt_const (c := g i p))).congr_of_eventuallyEq
    filter_upwards [hc,hz,he] with t h h' ht
    change _ = (sobolevEmbed (s:=4) (by norm_num) (z t i) (WithLp.toLp 2 (0:Space))).re + _
    rw [rep_value (h' i) (by norm_num) (h i).1.continuous,Complex.ofReal_re,
      WithLp.ofLp_toLp,ht i,sub_add_cancel]
  have h₂ : ContDiffAt ℝ ∞ (fun t => g i (p+t)) (p-p) := by rwa [sub_self]
  simpa [Function.comp_def,add_sub_cancel] using h₂.comp (f:=fun t => t-p) p (contDiffAt_id.sub (contDiffAt_const (c:=p)))

end Dust.Spectral.Spatial
