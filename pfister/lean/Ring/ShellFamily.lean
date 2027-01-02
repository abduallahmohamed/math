import Ring.ShellGain
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {U : Set Space} {s r : ℝ} {hs : 3/2 < s}

open scoped BoundedContinuousFunction

abbrev Shells := ℕ →ᵇ Coeff
abbrev Samples := spatialAmp × (Fin 3 → spatialAmp) × Shells

def sampleAt (j : ℕ) : Samples →L[ℝ] Interior :=
  (ContinuousLinearMap.id ℝ spatialAmp).prodMap
    ((ContinuousLinearMap.id ℝ (Fin 3 → spatialAmp)).prodMap
      (BoundedContinuousFunction.evalCLM ℝ j))

theorem sample_bound (z : Samples) (j : ℕ) : ‖sampleAt j z‖ ≤ ‖z‖ := by
  change ‖(z.1,z.2.1,z.2.2 j)‖ ≤ _
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨norm_fst_le z,(norm_fst_le z.2).trans (norm_snd_le z),
    (z.2.2.norm_coe_le_norm j).trans ((norm_snd_le z.2).trans (norm_snd_le z))⟩

theorem shell_family (hs : 3/2 < s) (R : ℕ → ℝ) (hR : ∀ j, 1 ≤ R j) :
    ∃ (χ : Cut band) (T : Samples →L[ℝ] Shells),
      (∀ x, 3/4 ≤ radial x → radial x ≤ 5 → χ.val x = 1) ∧
      ∀ z f, (∀ j, ShellData hs (R j) (sampleAt j z) f) →
        ∀ j, LocalRep (s+2) (T z j) (χ.val * rescale 1 (R j) f) := by
  obtain ⟨χ,C,hχ,h⟩ := shell_gain hs
  choose L hl he using fun j => h (R j) (hR j)
  have hc := (norm_nonneg (L 0)).trans (hl 0)
  let F := fun (z : Samples) j => L j (sampleAt j z)
  have hd (z) : Continuous (F z) := continuous_of_discreteTopology
  have hu (z j) : ‖F z j‖ ≤ C * ‖z‖ :=
    ((L j).le_of_opNorm_le (hl j) _).trans (mul_le_mul_of_nonneg_left (sample_bound z j) hc)
  let A : Samples →ₗ[ℝ] Shells :=
    { toFun := fun z => BoundedContinuousFunction.ofNormedAddCommGroup _ (hd z) _ (hu z)
      map_add' := by
        intro z w
        ext j : 1
        change F (z+w) j = F z j + F w j
        simp [F]
      map_smul' := by
        intro a z
        ext j : 1
        change F (a • z) j = a • F z j
        simp [F] }
  have ha (z) : ‖A z‖ ≤ C * ‖z‖ :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le (hd z) (by positivity) (hu z)
  exact ⟨χ,A.mkContinuous C ha,hχ,fun z f hz j => he j _ f (hz j)⟩

end Dust.Spectral.Spatial
