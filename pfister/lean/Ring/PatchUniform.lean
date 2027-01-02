import Ring.PatchInverse
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

variable {r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

theorem patch_uniform {z w : Pieces} {f g : Space → ℝ} (hr : 1 ≤ r)
    (hf : Patch hs 0 r z f) (hg : Patch hs 0 r w g) (p : Space) :
    ‖f p - g p‖ ≤ ‖sobolevEmbed hs‖ * ‖z-w‖ := by
  have h (a b : Coeff) (q : Domain) (ha : sobolevEmbed hs a q = (f p : ℂ))
      (hb : sobolevEmbed hs b q = (g p : ℂ)) (hl : ‖a-b‖ ≤ ‖z-w‖) :
      ‖f p - g p‖ ≤ ‖sobolevEmbed hs‖ * ‖z-w‖ := by
    have he : sobolevEmbed hs (a-b) q = ((f p - g p : ℝ) : ℂ) := by
      rw [map_sub,sub_apply,ha,hb,Complex.ofReal_sub]
    rw [← Complex.norm_real,← he]
    exact ((sobolevEmbed hs _).norm_coe_le_norm q).trans (((sobolevEmbed hs).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hl (norm_nonneg _)))
  rcases le_total (radial p) r with hl|hl
  · exact h z.1 w.1 (WithLp.toLp 2 p) (hf.1 _ (show radial p ≤ 2*r by linarith))
      (hg.1 _ (show radial p ≤ 2*r by linarith)) (norm_fst_le (z-w))
  obtain ⟨j,hj,hk⟩ := dyad_cover hr _ hl
  let R := dyad r j
  have h0 : 0 < R := lt_of_lt_of_le (by linarith : 0 < r) (dyad_bound hr j)
  let q := WithLp.toLp 2 (R⁻¹ • p)
  have he : radial q.ofLp = R⁻¹ * radial p := by
    change radial (R⁻¹ • p) = _
    rw [radial_scale,abs_of_pos (inv_pos.mpr h0)]
  have h1 : 1 ≤ radial q.ofLp := by rw [he,le_inv_mul_iff₀ h0,mul_one]; exact hj
  have h2 : radial q.ofLp ≤ 4 := by
    rw [he,inv_mul_le_iff₀ h0]; change radial p ≤ 2*R at hk; linarith
  have hh : dyad r j • q.ofLp = p := smul_inv_smul₀ h0.ne' _
  apply h (z.2 j) (w.2 j) q
  · rw [hf.2 j q h1 h2,rescale,pow_zero,one_mul,hh]
  · rw [hg.2 j q h1 h2,rescale,pow_zero,one_mul,hh]
  exact ((z-w).2.norm_coe_le_norm j).trans (norm_snd_le (z-w))

theorem LocalPatch.negative {f : E → Space → ℝ} (hf : LocalPatch hs 0 r x f)
    (hr : 1 ≤ r) (h0 : ∀ p, f x p = -1) : ∀ᶠ y in 𝓝 x, ∀ p, f y p < 0 := by
  obtain ⟨A,ha,hA⟩ := hf
  have ht : ContinuousAt (fun y => ‖sobolevEmbed hs‖ * ‖A y - A x‖) x :=
    continuousAt_const.mul (ha.continuousAt.sub continuousAt_const).norm
  filter_upwards [hA,ht.eventually (gt_mem_nhds (a := (1:ℝ)) (by simp))] with y hy hz
  intro p
  have h := (patch_uniform hr hy hA.self_of_nhds p).trans_lt hz
  rw [h0,Real.norm_eq_abs,abs_lt] at h
  linarith

end Dust.Spectral.Spatial
