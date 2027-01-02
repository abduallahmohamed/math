import Ring.WeightedSource
import Ring.SpatialCanonical
import Ring.MoveDecay
import Ring.NewtonExpansion

noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 500000
variable {s : ℝ}

def branchMetric (hs : 3/2 < s-1) (r : ℝ) (u : Motion hs)
    (b : Index → Index → weightedSource hs r) : Dust.Metric :=
  fun x i j => movingDensity (canonicalChart hs) u (amplitude hs r (b i j)) x

theorem chart_uniform (hs : 3/2 < s-1) (v : Motion hs) (p : Space) :
    ‖(canonicalChart hs).u v p‖ ≤ ‖sobolevEmbed (show 3/2 < s by linarith)‖ * ‖v‖ := by
  let h : 3/2 < s := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖(sobolevEmbed h (v.val i) (WithLp.toLp 2 p)).re‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    (((sobolevEmbed h (v.val i)).norm_coe_le_norm _).trans
      (((sobolevEmbed h).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm v.val i) (norm_nonneg _))))

theorem chart_inverse_limit (hs : 3/2 < s-1) (x : Space) :
    Tendsto (fun v => Function.invFun (movedPoint (canonicalChart hs) v) x)
      (𝓝 (0 : Motion hs)) (𝓝 x) := by
  let K := ‖sobolevEmbed (show 3/2 < s by linarith)‖
  have ht : Tendsto (fun v : Motion hs => K * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (id : Motion hs → Motion hs) (𝓝 0) (𝓝 0) from tendsto_id).norm.const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [moved_regular (canonicalChart hs)] with v hv
  let p := Function.invFun (movedPoint (canonicalChart hs) v) x
  have he : p + (canonicalChart hs).u v p = x :=
    Function.rightInverse_invFun hv.1.surjective x
  change ‖p - x‖ ≤ _
  rw [show p - x = -(canonicalChart hs).u v p by rw [← he]; abel, norm_neg]
  exact chart_uniform hs v p

theorem branch_limits (hs : 3/2 < s-1) {r : ℝ} {u : ℝ → Motion hs}
    {b : ℝ → Index → Index → weightedSource hs r} {a : Index → Index → weightedSource hs r}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (hb : Tendsto b (𝓝[>] 0) (𝓝 a)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), DecaySource C (branchMetric hs r (u d) (b d))) ∧
    ∀ x i j, Tendsto (fun d => branchMetric hs r (u d) (b d) x i j) (𝓝[>] 0)
      (𝓝 (sourceField (amplitude hs r (a i j)) x)) := by
  let L := canonicalChart hs
  let A := amplitude hs r
  constructor
  · let K := ‖sobolevEmbed (show 3/2 < s by linarith)‖
    have hk : 0 ≤ K := norm_nonneg _
    refine ⟨‖A‖ * (‖a‖ + 1) * (3 + 2*K)^4, by positivity, ?_⟩
    have hv : ∀ᶠ v in 𝓝 (0 : Motion hs), L.cost * ‖v‖ < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [hu.eventually hv, hu.eventually (moved_regular L),
      hu.eventually (movingDensity_apply L), hu.eventually (moving_decay L),
      hu.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Motion hs)‖ < (1:ℝ))),
      hb.norm.eventually (gt_mem_nhds (by linarith : ‖a‖ < ‖a‖ + 1))]
      with d hcost hreg he hd huv hbv
    intro i j
    refine ⟨(hd _).1,fun y => ?_⟩
    obtain ⟨p,rfl⟩ := hreg.1.surjective y
    change |movingDensity L (u d) (A (b d i j)) (movedPoint L (u d) p)| ≤ _
    rw [he,abs_mul,abs_of_nonneg (massWeight_nn p),mul_comm (massWeight p),mul_assoc]
    have hz : ‖L.u (u d) 0‖ ≤ K :=
      (chart_uniform hs _ _).trans (mul_le_of_le_one_right hk huv.le)
    apply mul_le_mul _ _ (massWeight_nn p) (by positivity)
    · rw [← Real.norm_eq_abs]
      exact ((A (b d i j)).norm_coe_le_norm _).trans ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (b d i) j).trans
          ((norm_le_pi_norm (b d) i).trans hbv.le)) (norm_nonneg _)))
    · exact (moved_weight_bound L hcost p).trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith only [hz]) 4) (massWeight_nn _))
  intro x i j
  have hp := (chart_inverse_limit hs x).comp hu
  have ha := A.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hb i) j)
  have hw : Continuous massWeight := by
    unfold massWeight
    exact ((continuous_const.add radial_cont).inv₀
      (fun p => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (radius_nn p)))).pow 4
  exact ((hw.tendsto x).comp hp).mul (ha.eval hp)

end Dust.Spectral.Spatial
