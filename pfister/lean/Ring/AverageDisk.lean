import Ring.AverageLift
import Ring.LabelPatch
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}


theorem disk_average (hs : 3/2 < s) (hn : ∃ n : ℕ, s = n)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    ∃ T : Coeff →L[ℝ] DiskH (show 1 < s by linarith), ∀ (a : Coeff) (g : XY → ℝ),
      (∀ p, rad (tubeLabel ε Y p) ≤ 2 → scalar hs a p = g (tubeLabel ε Y p)) →
      ∀ z ∈ closedRegion 2, diskValue (show 1 < s by linarith) (T a) z = g z := by
  obtain ⟨χ,hχ⟩ := avg_window
  obtain ⟨β,hβ,_⟩ := ball_cut (by norm_num : (0:ℝ)<2)
  obtain ⟨A,hA⟩ := average_lift hs hn he hy χ β
  let ht : 1 < s := by linarith
  refine ⟨(restrictH ht).comp A,?_⟩
  intro a g hg z hz
  have hr : A a ∈ realPlane ht := by
    intro p
    rw [hA a p]
    rfl
  rw [ContinuousLinearMap.comp_apply, restrict_value ht hr hz]
  change (Spectral.sobolevEmbed ht (A a) (Finite.xy.symm z)).re = _
  rw [hA a,Finite.xy.apply_symm_apply,Complex.ofReal_re]
  refine avg_recovers he hy hχ ?_ z (Real.sqrt_le_iff.mpr ⟨by norm_num,hz⟩)
  intro p hp
  rw [Pi.mul_apply,hβ _ (tube_window_bounds he hy _ hp).2,one_mul,hg p hp]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {r : ℝ} {f : E → XY → ℝ}

def DiskFamily (ht : 1 < s) (x : E) (f : E → XY → ℝ) : Prop :=
  ∃ A : E → DiskH ht, ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in 𝓝 x, ∀ z ∈ closedRegion 2,
    diskValue ht (A y) z = f y z

theorem LabelPatch.disk {hs : 3/2 < s} (h : LabelPatch hs r x ε Y f) (hr : 1 ≤ r)
    (hn : ∃ n : ℕ, s = n) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y) :
    DiskFamily (show 1 < s by linarith) x f := by
  obtain ⟨F,⟨A,ha,hA⟩,hF⟩ := h
  obtain ⟨T,hT⟩ := disk_average hs hn he hy
  refine ⟨fun y => T (A y).1,T.contDiff.contDiffAt.comp x ha.fst,?_⟩
  filter_upwards [hA,hF] with y hb h
  apply hT
  intro p hp
  have hu := (tube_window_bounds he hy p hp).2
  have hval := hb.1 (WithLp.toLp 2 p) (show radial p ≤ 2*r by linarith)
  exact (congrArg Complex.re hval).trans (h p hp)

end Dust.Spectral.Spatial
