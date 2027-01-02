import Ring.ArcSeed
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

lemma fullState_deriv {u : XY → XY} {e t : ℝ} (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (hu : ContDiff ℝ 2 u)
    {r : ℝ} (hr : r ∈ Ioc (3/2:ℝ) 2) (s : ℝ) :
    HasDerivAt (fullState u r) (arcRhs e t r u (fullState u r s)) s := by
  let X := deform u
  let F := fun s => (X (turnXY s (r,0)),velocity X (turnXY s (r,0)))
  have hx : ContDiff ℝ 2 X := contDiff_id.add hu
  have hr' : r ∈ Ioc (0:ℝ) 2 := ⟨by linarith [hr.1],hr.2⟩
  have ht (s : ℝ) := turned_mem hr' s
  have hd (s : ℝ) : HasDerivAt (fun v => X (turnXY v (r,0))) (velocity X (turnXY s (r,0))) s :=
    (turnD_lap (hx.fst.of_le (by norm_num)) r s).prodMk (turnD_lap (hx.snd.of_le (by norm_num)) r s)
  have h := hb.everywhere he hu _ (ht s)
  have hp : speedSq (turnXY s (r,0)) = speedSq (r,0) := by rw [speedSq,rad_turnXY]; rfl
  rw [hp] at h
  have ha : turnAccel X (turnXY s (r,0)) = collarAccel e t r u (X (turnXY s (r,0))) :=
    (inv_smul_smul₀ (clock_positive (r,0)).ne' _).symm.trans
      (congrArg (fun v : XY => (speedSq (r,0))⁻¹ • v) (eq_sub_of_add_eq h))
  change HasDerivAt F (velocity X (turnXY s (r,0)),collarAccel e t r u (X (turnXY s (r,0)))) s
  rw [← ha]
  exact (hd s).prodMk ((turnD_lap (turnD_c1 hx.fst) r s).prodMk
    (turnD_lap (turnD_c1 hx.snd) r s))

theorem arc_window {u : XY → XY} (hu : ContDiff ℝ 2 u) (θ : ℝ) :
    ∃ W : ℝ × ℝ → ArcPath, Continuous W ∧
      ∀ (p : ℝ × ℝ) (s : ArcTime), W p s = fullState u p.1 (θ + p.2*s.val) := by
  have hx : ContDiff ℝ 2 (deform u) := contDiff_id.add hu
  have hv : Continuous (velocity (deform u)) :=
    (turnD_c1 hx.fst).continuous.prodMk (turnD_c1 hx.snd).continuous
  have ht : Continuous (fun z : (ℝ × ℝ) × ArcTime =>
      turnXY (θ + z.1.2*z.2.val) (z.1.1,0)) := by unfold turnXY; fun_prop
  let F : C((ℝ × ℝ) × ArcTime,OrbitState) :=
    ⟨fun z => fullState u z.1.1 (θ + z.1.2*z.2.val),
      (hx.continuous.comp ht).prodMk (hv.comp ht)⟩
  exact ⟨F.curry,F.curry.continuous,fun _ _ => rfl⟩

theorem arc_window_rhs {u : XY → XY} {e t : ℝ} (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (r : CollarRadius) (θ : ℝ) :
    let f := ContinuousMap.const ArcTime (fullState u r θ)
    ∃ G : ℝ → ArcPath → ArcPath,
      (∀ᶠ z in 𝓝 (r.val,f), ContDiffAt ℝ ∞ (Function.uncurry G) z) ∧
      ∀ᶠ g in 𝓝 f, ∀ q s, G q g s = arcRhs e t q u (g s) := by
  intro f
  obtain ⟨_,hc⟩ := hb.1
  obtain ⟨U,ho,hs,hu⟩ := arc_open_all hc he t (arc_radius r)
  obtain ⟨H,_,hh,hv,_⟩ := arc_compose ho hs (f := f) (fun _ => hu θ)
  let c := fun q : ℝ => speedSq (r.val,0) / speedSq (q,0)
  refine ⟨fun q g => arcScale (c q) (H g),?_,?_⟩
  · filter_upwards [(continuous_snd.tendsto (r.val,f)).eventually hh] with z hz
    have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ArcPath => c p.1) z :=
      contDiffAt_const.fun_div
        (Clock.speed_smooth.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt
        (clock_positive (z.1,0)).ne'
    exact arc_scale_smooth.contDiffAt.comp z
      (hd.prodMk (hz.comp (f := Prod.snd) z contDiffAt_snd))
  · filter_upwards [hv] with g hg
    intro q s
    rw [arcScale_apply,hg]
    exact (arc_rescale e t r q u _).symm
end Dust.Spectral
