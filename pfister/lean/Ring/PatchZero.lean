import Ring.LocalProduct

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem unscale_shells (q : ℕ) (hr : 1 ≤ r) :
    ∃ T : Shells →L[ℝ] Shells, ∀ b j, T b j = ((dyad r j)^q)⁻¹ • b j := by
  let L := fun j => ((dyad r j)^q)⁻¹ • (BoundedContinuousFunction.evalCLM ℝ j : Shells →L[ℝ] Coeff)
  have hb (b : Shells) (j : ℕ) : ‖L j b‖ ≤ 1 * ‖b‖ := by
    have h : 1 ≤ (dyad r j)^q := one_le_pow₀ (hr.trans (dyad_bound hr j))
    change ‖((dyad r j)^q)⁻¹ • b j‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
    exact mul_le_mul (inv_le_one_of_one_le₀ h) (b.norm_coe_le_norm j) (norm_nonneg _) zero_le_one
  exact bounded_rows L 1 zero_le_one hb

theorem LocalPatch.forget_weight {hs : 3/2 < s} {q : ℕ} {x : E} {f : E → Space → ℝ}
    (hf : LocalPatch hs q r x f) (hr : 1 ≤ r) : LocalPatch hs 0 r x f := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨T,hT⟩ := unscale_shells q hr
  refine ⟨fun y => ((A y).1,T (A y).2),ha.fst.prodMk (T.contDiff.contDiffAt.comp _ ha.snd),?_⟩
  filter_upwards [hA] with y hy
  refine ⟨hy.1,?_⟩
  intro j p hl hu
  have h : 1 ≤ dyad r j := hr.trans (dyad_bound hr j)
  have hn : dyad r j ^ q ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le h).ne'
  change sobolevEmbed hs (T (A y).2 j) p = _
  rw [hT,map_smul]
  change ((dyad r j)^q)⁻¹ • sobolevEmbed hs ((A y).2 j) p = _
  rw [hy.2 j p hl hu,Complex.real_smul,← Complex.ofReal_mul]
  simp only [rescale,inv_mul_cancel_left₀ hn,pow_zero,one_mul]

theorem localPatch_one (hs : 3/2 < s) (hr : 1 ≤ r) (x : E) : LocalPatch hs 0 r x 1 := by
  let χ : ContDiffBump (0 : Domain) := ⟨2*r+4,2*r+5,by linarith,by linarith⟩
  obtain ⟨a,ha⟩ := smooth_coord hs (Complex.ofRealCLM.contDiff.comp χ.contDiff)
    (χ.hasCompactSupport.comp_left rfl)
  have he (p : Domain) (hp : radial p.ofLp ≤ 2*r+4) : sobolevEmbed hs a p = 1 := by
    have hd : dist p 0 ≤ 2*r+4 := by
      rw [dist_zero_right]
      rw [radial_euclidean] at hp
      exact hp
    rw [ha]
    change (χ p : ℂ) = 1
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr hd),Complex.ofReal_one]
  let z : Pieces := (a,BoundedContinuousFunction.const ℕ a)
  refine ⟨fun _ => z,contDiffAt_const,Eventually.of_forall fun _ => ⟨?_,?_⟩⟩
  · intro p hp
    simpa using he p (by linarith)
  intro j p _ hu
  change sobolevEmbed hs a p = (rescale 0 (dyad r j) (1 : Space → ℝ) p.ofLp : ℂ)
  simp [rescale, he p (by linarith)]

end Dust.Spectral.Spatial
