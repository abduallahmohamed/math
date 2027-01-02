import Ring.ChartChangeC2
import Ring.JointScalar
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private theorem correction_aux (f : Coeff → Space → ℝ)
    (hd : ContDiff ℝ 2 (fun q : Coeff × Space => f q.1 q.2))
    {b : E → Coeff} (hb : ContDiffAt ℝ ∞ b x) (P : E → Space → Space) (p : Space)
    (hc : ContDiffAt ℝ 2 (fun q : E × Space => P q.1 q.2) (x,p)) :
    ContDiffAt ℝ 2 (Function.uncurry (fun y z => f (b y) (P y z) - f (b y) z)) (x,p) := by
  have hb' : ContDiffAt ℝ 2 (fun q : E × Space => b q.1) (x,p) :=
    (hb.of_le (by simp)).comp (x,p) contDiffAt_fst
  exact (hd.contDiffAt.comp (x,p) (hb'.prodMk hc)).sub
    (hd.contDiffAt.comp (x,p) (hb'.prodMk contDiffAt_snd))

variable {s : ℝ} {hs : 3/2 < s-1} {u : E → Motion hs}

theorem correction_coeff {v : E → Motion fourthOrder} (ha : 5 ≤ s)
    (hu : LocalMotion hs 8 x u) (hv : LocalMotion fourthOrder 8 x v)
    {b : E → Coeff} (hb : ContDiffAt ℝ ∞ b x) :
    ∃ A : E → weightedSource thirdOrder 8, Tendsto A (𝓝 x) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 x, sourceField (amplitude thirdOrder 8 (A y)) =
        fun p => scalar hs (b y) (chartChange hs fourthOrder (u y) (v y) p) - scalar hs (b y) p := by
  apply small_change
  · intro p
    have hc := change_c2 hu hv (moved_c2 hs (scalar_joint_c2 _ (by linarith)))
      (moved_c2 fourthOrder (scalar_joint_c2 _ (by norm_num))) p
    exact correction_aux (scalar hs) (scalar_joint_c2 hs (by linarith)) hb
      (fun y => chartChange hs fourthOrder (u y) (v y)) p hc
  · funext p
    simp only [hu.2.1,hv.2.1,change_zero,sub_self,Pi.zero_apply]
  filter_upwards [change_fixed hu hv] with y hy
  intro p hp
  rw [hy p hp,sub_self]

end Dust.Spectral.Spatial
