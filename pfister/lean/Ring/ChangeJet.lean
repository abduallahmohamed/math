import Ring.RepCfour
import Ring.ZoomJet

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial

private def changeD (s : ℝ) (i : Index) : Coeff →L[ℝ] Coeff :=
  Fin.cases 0 (diff s) i

private theorem changeD_rep {s : ℝ} (hs : 3/2 < s-1)
    {a : Coeff} {f : Space → ℝ} (h : LocalRep s a f) (hf : ContDiff ℝ 1 f)
    (i : Index) : LocalRep (s-1) (changeD s i a) (partialD i f) := by
  apply rep_embed hs
  intro p
  cases i using Fin.cases with
  | zero =>
    have hz : spacePart (basis 0) = 0 := by ext k; simp [spacePart,basis]
    simp [changeD,partialD,hz]
  | succ i =>
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp p.ofLp
      (hf.differentiable one_ne_zero p.ofLp).hasFDerivAt).hasLineDerivAt (spacePart (basis i.succ))
    have he := embed_derivative hs a i p
    have ha : (axes i).ofLp = spacePart (basis i.succ) := by
      ext k
      simp [spacePart,basis,axes,EuclideanSpace.basisFun_apply,Pi.single_apply]
    simp only [rep_value h (show 3/2 < s by linarith) hf.continuous,
      WithLp.ofLp_add, WithLp.ofLp_smul,ha] at he
    change sobolevEmbed hs (diff s i a) p = _
    exact he.unique hd

/-- Value, stationary gradient and Hessian of an H⁴ change, all in H². -/
def changeJet : Coeff →L[ℝ] ZoomJet :=
  (lower (by norm_num : (2:ℝ) ≤ 4)).prod
    ((ContinuousLinearMap.pi fun i : Index =>
        (lower (by norm_num : (2:ℝ) ≤ 4-1)).comp (changeD 4 i)).prod
      (ContinuousLinearMap.pi fun i : Index => ContinuousLinearMap.pi fun j : Index =>
        (changeD (4-1) i).comp (changeD 4 j)))

theorem changeJet_rep {a : Coeff} {f : Space → ℝ} (h : LocalRep 4 a f)
    (hf : ContDiff ℝ 2 f) :
    LocalRep 2 (changeJet a).1 f ∧
    (∀ i, LocalRep 2 ((changeJet a).2.1 i) (partialD i f)) ∧
    ∀ i j, LocalRep 2 ((changeJet a).2.2 i j) (partialD i (partialD j f)) := by
  have h1 := changeD_rep (by norm_num : (3:ℝ)/2 < 4-1) h (hf.of_le (by norm_num))
  refine ⟨rep_lower h (by norm_num), fun i => rep_lower (h1 i) (by norm_num),?_⟩
  intro i j
  have hg : ContDiff ℝ 1 (partialD j f) := (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hh := changeD_rep (by norm_num : (3:ℝ)/2 < 4-1-1) (h1 j) hg i
  rw [show (4:ℝ)-1-1 = 2 by norm_num] at hh
  exact hh

theorem changeJet_eval {a : Coeff} {f : Space → ℝ} (h : LocalRep 4 a f)
    (hf : ContDiff ℝ 2 f) (p : Domain) :
    let ev := fun b => sobolevEmbed (s := 2) (by norm_num) b p
    ev (changeJet a).1 = (f p.ofLp : ℂ) ∧
    (∀ i, ev ((changeJet a).2.1 i) = (partialD i f p.ofLp : ℂ)) ∧
    ∀ i j, ev ((changeJet a).2.2 i j) = (partialD i (partialD j f) p.ofLp : ℂ) := by
  obtain ⟨hu,hv,hw⟩ := changeJet_rep h hf
  have hg (i : Index) : ContDiff ℝ 1 (partialD i f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  refine ⟨rep_value hu _ hf.continuous p, fun i => rep_value (hv i) _ (hg i).continuous p,?_⟩
  intro i j
  exact rep_value (hw i j) _ (((hg j).continuous_fderiv one_ne_zero).clm_apply continuous_const) p

end Dust.Spectral.Spatial
