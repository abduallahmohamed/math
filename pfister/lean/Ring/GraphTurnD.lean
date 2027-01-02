import Ring.MotionGraph
import Ring.AngularMean

noncomputable section
open Dust.Clock Dust.Spin Dust.Finite Real Set
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 700000

lemma turnD_lap {f : XY → ℝ} (hf : ContDiff ℝ 1 f) (r θ : ℝ) :
    HasDerivAt (fun φ => f (turnXY φ (r,0))) (turnD f (turnXY θ (r,0))) θ := by
  have h : HasDerivAt (fun φ => turnXY φ (r,0))
      (-(turnXY θ (r,0)).2,(turnXY θ (r,0)).1) θ := by
    simpa [turnXY] using (((hasDerivAt_cos θ).const_mul r).prodMk
      ((hasDerivAt_sin θ).const_mul r))
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ h

lemma turnD_lap_encode {f g : XY → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (r : ℝ) :
    deriv (fun θ => encode (f (turnXY θ (r,0)),g (turnXY θ (r,0)))) =
    fun θ => encode (turnD f (turnXY θ (r,0)),turnD g (turnXY θ (r,0))) := by
  funext θ
  exact ((turnD_lap hf r θ).ofReal_comp.sub
    ((turnD_lap hg r θ).ofReal_comp.mul_const Complex.I)).deriv

lemma turnD_c1 {f : XY → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (turnD f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_snd.neg.prodMk contDiff_fst)

lemma turnD_add_coord {f : XY → ℝ} (hf : ContDiff ℝ 2 f)
    (L : XY →L[ℝ] ℝ) (x : XY) :
    turnD (turnD (fun p => L p + f p)) x = turnD (turnD f) x - L x := by
  have he : turnD (fun p => L p + f p) = fun p => L (-p.2,p.1) + turnD f p := by
    funext p
    unfold turnD
    rw [fderiv_fun_add L.differentiableAt (hf.differentiable (by norm_num) p),L.fderiv]
    rfl
  let M : XY →L[ℝ] XY := (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  rw [he]
  change fderiv ℝ (fun p => L.comp M p + turnD f p) x (-x.2,x.1) = _
  rw [fderiv_fun_add (L.comp M).differentiableAt ((turnD_c1 hf).differentiable one_ne_zero x),
    (L.comp M).fderiv,add_apply,ContinuousLinearMap.comp_apply]
  change L (-x) + turnD (turnD f) x = _
  rw [map_neg,add_comm,sub_eq_add_neg]

lemma graph_turnD_components (ha : 1 < a-2) :
    let h : 1 < a := by linarith
    ∀ (z : motionGraph h) x, x ∈ closedRegion 2 →
    (turnD (turnD (diskValue h z.val.1.1)) x,turnD (turnD (diskValue h z.val.1.2)) x) =
    vectorValue h z.val.2 x := by
  intro h z x hx
  let f := diskValue h z.val.1.1
  let g := diskValue h z.val.1.2
  have hf : ContDiff ℝ 2 f := disk_c2 ha _
  have hg : ContDiff ℝ 2 g := disk_c2 ha _
  let u := fun y => (turnD (turnD f) y,turnD (turnD g) y)
  have hc : Continuous u :=
    (((turnD_c1 hf).continuous_fderiv one_ne_zero).clm_apply
      (continuous_snd.neg.prodMk continuous_fst)).prodMk
      (((turnD_c1 hg).continuous_fderiv one_ne_zero).clm_apply
      (continuous_snd.neg.prodMk continuous_fst))
  have hw : Continuous (vectorValue h z.val.2) :=
    (disk_c2 ha z.val.2.1).continuous.prodMk (disk_c2 ha z.val.2.2).continuous
  let θ := (asC x).arg
  let y := fun r : ℝ => turnXY θ (r,0)
  have hy : Continuous y := by unfold y turnXY; fun_prop
  have hs : Ioc (0:ℝ) 2 ⊆ {r | u (y r) = vectorValue h z.val.2 (y r)} := by
    intro r hr
    have ht := graph_laps ha z r hr
    change deriv (deriv (fun φ => encode (f (turnXY φ (r,0)),g (turnXY φ (r,0))))) =
      lapValue h z.val.2 r at ht
    rw [turnD_lap_encode (hf.of_le (by norm_num)) (hg.of_le (by norm_num)),
      turnD_lap_encode (turnD_c1 hf) (turnD_c1 hg)] at ht
    have he : encode (u (y r)) = encode (vectorValue h z.val.2 (y r)) := congrFun ht θ
    refine Prod.ext ?_ ?_
    · simpa [encode] using congrArg Complex.re he
    · simpa [encode] using congrArg Complex.im he
  have hd := closure_minimal hs (isClosed_eq (hc.comp hy) (hw.comp hy))
  rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 2)] at hd
  have ht : ‖asC x‖ ∈ Icc (0:ℝ) 2 := by
    refine ⟨norm_nonneg _,?_⟩
    rw [asC_norm,rad]
    exact sqrt_le_iff.mpr ⟨by norm_num,hx⟩
  have hz : y ‖asC x‖ = x := by
    simp only [y,turnXY,zero_mul,sub_zero,add_zero]
    exact Prod.ext (Complex.norm_mul_cos_arg (asC x)) (Complex.norm_mul_sin_arg (asC x))
  have hh : u (y ‖asC x‖) = vectorValue h z.val.2 (y ‖asC x‖) := hd ht
  rw [hz] at hh
  exact hh

theorem graph_turnD (ha : 1 < a-2) :
    let h : 1 < a := by linarith
    ∀ (z : motionGraph h) x, x ∈ closedRegion 2 →
    (turnD (turnD (fun y => (deform (vectorValue h z.val.1) y).1)) x,
     turnD (turnD (fun y => (deform (vectorValue h z.val.1) y).2)) x) =
    vectorValue h z.val.2 x - x := by
  intro h z x hx
  rw [← graph_turnD_components ha z x hx]
  exact Prod.ext (turnD_add_coord (disk_c2 ha z.val.1.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x)
    (turnD_add_coord (disk_c2 ha z.val.1.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x)

end Dust.Spectral
