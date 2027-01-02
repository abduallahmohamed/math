import Ring.LowerValues
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

lemma lower_reflection (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (v : DiskVector ha) (hv : lowerVector ha hb h v ∈ mirrorDisk hb) :
    v ∈ mirrorDisk ha := by
  intro x hx
  have hy : (x.1,-x.2) ∈ closedRegion 2 := by simpa [closedRegion] using hx
  have he := hv x hx
  rw [lowerVector_value _ _ _ _ hy,lowerVector_value _ _ _ _ hx] at he
  exact he

lemma lower_mirror_range (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (y : DiskOutput hb × ℝ) (hy : y ∈ range (mirrorIn hb))
    (hr : diskResult hb y.1 ∈ range (lowerVector ha hb h)) :
    ∃ Y, lowerOutput ha hb h (mirrorIn ha Y) = y := by
  obtain ⟨V,hv⟩ := hr
  obtain ⟨w,rfl⟩ := hy
  have hm : lowerVector ha hb h V ∈ mirrorDisk hb := by
    rw [hv]
    exact w.1.property
  exact ⟨(⟨V,lower_reflection ha hb h V hm⟩,w.2),Prod.ext hv rfl⟩

def InverseGain (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)) : Prop :=
  ∀ v, diskResult hb (D v).1 ∈ range (lowerVector ha hb h) →
    v ∈ range (lowerState ha hb h)

theorem inverse_gain (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (A : (motionGraph ha × ℝ) →L[ℝ] (DiskOutput ha × ℝ))
    (B : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ))
    (P : (motionGraph ha × ℝ) ≃L[ℝ] (mirrorDisk ha × ℝ))
    (Q : (motionGraph hb × ℝ) ≃L[ℝ] (mirrorDisk hb × ℝ))
    (hp : ∀ v, A v = mirrorIn ha (P v)) (hq : ∀ v, B v = mirrorIn hb (Q v))
    (hc : ∀ v, lowerOutput ha hb h (A v) = B (lowerState ha hb h v)) :
    InverseGain ha hb h B := by
  intro v hv
  obtain ⟨Y,hY⟩ := lower_mirror_range ha hb h (B v) ⟨Q v,(hq v).symm⟩ hv
  refine ⟨P.symm Y,Q.injective ((mirrorIn hb).injective ?_)⟩
  rw [← hq,← hq,← hc,hp,P.apply_symm_apply,hY]

theorem gain_near (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    NearThin (fun e z => SmoothRoot ba hn e z →
      SmoothRoot bb hm e (lowerState ha hb h z) →
      InverseGain ha hb h (fderiv ℝ (thinResidual bb hm e) (lowerState ha hb h z))) := by
  intro ha hb
  obtain ⟨s,hs,he⟩ := lower_values_near ba bb h hn hm
  refine ⟨interior s,interior_mem_nhds.mpr hs,?_⟩
  filter_upwards [he] with e hh
  intro hi z hz hA hB
  obtain ⟨P,hp⟩ := hA.1.2.2.2.1
  obtain ⟨Q,hq⟩ := hB.1.2.2.2.1
  apply inverse_gain ha hb h _ _ P Q hp hq
  let L := lowerMotion ha hb h
  let M := lowerOutput ha hb h
  let F := thinResidual ba hn ⟨e,hi⟩
  let G := thinResidual bb hm ⟨e,hi⟩
  have heq : M ∘ F =ᶠ[𝓝 z] G ∘ L :=
    (show ∀ᶠ w in 𝓝 z, w ∈ s from mem_interior_iff_mem_nhds.mp hz).mono (hh hi)
  have hf : DifferentiableAt ℝ F z := hA.2.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G (L z) := hB.2.differentiableAt (by simp)
  have h₁ := M.hasFDerivAt.comp z hf.hasFDerivAt
  have h₂ := hg.hasFDerivAt.comp z L.hasFDerivAt
  intro v
  exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq heq)) v
end Dust.Spectral
