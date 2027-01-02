import Ring.FlatStrict
noncomputable section
open Filter Topology Set
namespace Dust.Spectral
variable {n : ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

lemma local_solve {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (A : E ≃L[ℝ] F)
    (h : HasStrictFDerivAt f A.toContinuousLinearMap 0) (hz : f 0 = 0)
    {S : Set E} (hs : S ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0:E), U ⊆ S ∧ ∀ᶠ y in 𝓝 (0:F), ∃! x, x ∈ U ∧ f x = y := by
  let g := h.localInverse f A 0
  let U := S ∩ {x | g (f x) = x}
  have hu : U ∈ 𝓝 (0:E) := inter_mem hs (h.eventually_left_inverse)
  refine ⟨U,hu,inter_subset_left,?_⟩
  rw [← hz]
  filter_upwards [(h.localInverse_tendsto) hu,h.eventually_right_inverse] with y hy he
  refine ⟨g y,⟨hy,he⟩,?_⟩
  rintro x ⟨hx,rfl⟩
  exact hx.2.symm

theorem flat_local (s : ℕ) (hs : 4 ≤ s) (hn : (s:ℝ) ≤ 2*n) :
    let h : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
    let ha : 1 < (s:ℝ)-2 := by
      have : (4:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    ∃ U ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ y in 𝓝 (0 : mirrorDisk h × ℝ),
      ∃! z, z ∈ U ∧ flatResidual ha hn z = forgetMirror h y := by
  intro h ha
  obtain ⟨F,he,hz,hd⟩ := symmetric_strict ha hn
  obtain ⟨A,hA⟩ := linear_inverse s hs hn
  have heq : A.toContinuousLinearMap = symmetricOperator ha hn :=
    ContinuousLinearMap.ext hA
  rw [← heq] at hd
  obtain ⟨U,hu,hsub,hsol⟩ := local_solve F A hd hz
    (S:={z | flatResidual ha hn z = forgetMirror h (F z)}) he
  refine ⟨U,hu,?_⟩
  filter_upwards [hsol] with y hy
  obtain ⟨z,⟨hz',hzy⟩,huniq⟩ := hy
  refine ⟨z,⟨hz',(show flatResidual ha hn z = forgetMirror h (F z) from hsub hz').trans
    (congrArg (forgetMirror h) hzy)⟩,?_⟩
  rintro x ⟨hx,hxy⟩
  apply huniq
  refine ⟨hx,?_⟩
  have hh := (show flatResidual ha hn x = forgetMirror h (F x) from hsub hx).symm.trans hxy
  have h₁ := congrArg Prod.fst hh
  have h₂ := congrArg Prod.snd hh
  exact Prod.ext (Subtype.ext h₁) h₂

end Dust.Spectral
