import Ring.CollarOrbit
noncomputable section
open Dust.Finite Filter Topology Asymptotics
open scoped RealInnerProductSpace
namespace Dust.Spectral

set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

private lemma joint_read {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : F → E →L[ℝ] ℝ) (hT : Continuous T)
    (D : E × F → F →L[ℝ] ℝ) (hD : Continuous D)
    (hd : ∀ (x : E) (y : F), HasFDerivAt (fun z => T z x) (D (x,y)) y) :
    ContDiff ℝ 1 (fun p : E × F => T p.2 p.1) := by
  let L := fun p : E × F => (T p.2).comp (ContinuousLinearMap.fst ℝ E F) +
    (D p).comp (ContinuousLinearMap.snd ℝ E F)
  have hL : Continuous L :=
    ((hT.comp continuous_snd).clm_comp continuous_const).add (hD.clm_comp continuous_const)
  have hf (p : E × F) : HasFDerivAt (fun q : E × F => T q.2 q.1) (L p) p := by
    have hmix : (fun q : E × F => (T q.2 - T p.2) (q.1 - p.1)) =o[𝓝 p] fun q => q - p := by
      apply IsLittleO.of_bound
      intro c hc
      have ht : Continuous (fun q : E × F => ‖T q.2 - T p.2‖) :=
        ((hT.comp continuous_snd).sub continuous_const).norm
      filter_upwards [ht.continuousAt.eventually (gt_mem_nhds
        (show ‖T p.2 - T p.2‖ < c by simpa using hc))] with q hq
      exact ((T q.2 - T p.2).le_opNorm _).trans
        (mul_le_mul (le_of_lt hq) (norm_fst_le (q-p)) (norm_nonneg _) hc.le)
    have hr := hasFDerivAt_iff_isLittleO.mp ((hd p.1 p.2).comp p hasFDerivAt_snd)
    rw [hasFDerivAt_iff_isLittleO]
    convert hmix.add hr using 1
    funext q
    simp [L,map_sub]
    abel
  exact contDiff_one_iff_fderiv.mpr ⟨fun p => (hf p).differentiableAt,
    by rw [show fderiv ℝ (fun p : E × F => T p.2 p.1) = L from funext fun p => (hf p).fderiv]; exact hL⟩

theorem realAt_joint {a : ℝ} (h : 1 < a) (ha : 1 < a-1) :
    ContDiff ℝ 1 (fun p : Coeff × Plane => realAt h p.2 p.1) := by
  let W := fun (i : Fin 2) (q : Coeff × Plane) => realAt ha q.2 (partialOp a i q.1)
  have hw (i : Fin 2) : Continuous (W i) :=
    ((continuous_realAt ha).comp continuous_snd).clm_apply
      ((partialOp a i).continuous.comp continuous_fst)
  let D := fun q : Coeff × Plane => W 0 q • innerSL ℝ (axes 0) + W 1 q • innerSL ℝ (axes 1)
  have hc : Continuous D := ((hw 0).smul continuous_const).add ((hw 1).smul continuous_const)
  apply joint_read (realAt h) (continuous_realAt h) D hc
  intro x p
  let f := fun q => realAt h q x
  have hd : ContDiff ℝ 1 f := by
    have ht : ContDiff ℝ ((1:ℕ) : WithTop ℕ∞) f :=
      Complex.reCLM.contDiff.comp (embed_finite 1 (by simpa using ha) x)
    simpa using ht
  have hf := (hd.differentiable one_ne_zero p).hasFDerivAt
  have he (i : Fin 2) : fderiv ℝ f p (axes i) = W i (x,p) := by
    have hu : HasDerivAt (fun t : ℝ => p + t • axes i) (axes i) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (axes i)).const_add p)
    have hn := (show HasFDerivAt f (fderiv ℝ f p) (p+(0:ℝ) • axes i) by
      simpa using hf).comp_hasDerivAt (0:ℝ) hu
    exact hn.unique (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (embed_derivative ha x i p))
  have heq : fderiv ℝ f p = D (x,p) := by
    ext v
    have hu := congrArg (fderiv ℝ f p) (axes.sum_repr' v)
    rw [Fin.sum_univ_two,map_add,map_smul,map_smul,he,he] at hu
    rw [← hu]
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  rw [← heq]
  exact hf

private lemma arc_read_pair {a : ℝ} (h : 1 < a) (ha : 1 < a-1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] Coeff) :
    ContDiff ℝ 1 (fun p : (E × E) × XY =>
      (realAt h (Finite.xy.symm p.2) (L p.1.1), realAt h (Finite.xy.symm p.2) (L p.1.2))) := by
  have ht := realAt_joint h ha
  have hw : ContDiff ℝ 1 (fun p : (E × E) × XY => Finite.xy.symm p.2) :=
    Finite.xy.symm.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ 1 (fun p : (E × E) × XY => L p.1.1) := L.contDiff.comp contDiff_fst.fst
  have h2 : ContDiff ℝ 1 (fun p : (E × E) × XY => L p.1.2) := L.contDiff.comp contDiff_fst.snd
  have hv1 := ht.comp (h1.prodMk hw)
  have hv2 := ht.comp (h2.prodMk hw)
  have hu := hv1.prodMk hv2
  simp only [Function.comp_def] at hu
  exact hu

theorem arc_eval {a : ℝ} (h : 1 < a) (ha : 1 < a-2) :
    ContDiff ℝ 1 (fun p : DiskVector h × XY => vectorValue h p.1 p.2) := by
  exact arc_read_pair h (by linarith) (extendH h)

end Dust.Spectral
