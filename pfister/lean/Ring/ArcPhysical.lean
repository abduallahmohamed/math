import Ring.ArcInverse
import Ring.CollarField

noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def arcRhs (e t r : ℝ) (u : XY → XY) (z : OrbitState) : OrbitState :=
  (z.2,collarAccel e t r u z.1)

def arcOrbit (u : XY → XY) (r : ℝ) (s : ArcTime) : OrbitState :=
  (deform u (turnXY s.val (r,0)),velocity (deform u) (turnXY s.val (r,0)))

lemma integral_arc {J : ArcPath →L[ℝ] ArcPath}
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    {F : ℝ → OrbitState} {G : OrbitState → OrbitState}
    (hd : ∀ s, HasDerivAt F (G (F s)) s)
    (hc : ∀ s, ContinuousAt G (F s))
    (h₀ : gate (F 0) = 0) (hπ : gate (F π) = 0) :
    ∃ f g : ArcPath, ∃ b : XY, (∀ s, f s = F s.val) ∧ (∀ s, g s = G (f s)) ∧
      f = arcLaunch b + J g ∧ arcGate f = 0 := by
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hG : Continuous (G ∘ F) := continuous_iff_continuousAt.mpr fun s =>
    (hc s).comp hF.continuousAt
  let f : ArcPath := ⟨fun s => F s.val, hF.comp continuous_subtypeVal⟩
  let g : ArcPath := ⟨fun s => G (F s.val), hG.comp continuous_subtypeVal⟩
  let b : XY := ((F 0).1.1,(F 0).2.2)
  have hb : launch b = F 0 := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show ((F 0).1.2,(F 0).2.1) = ((0:ℝ),0) from h₀)
    exact Prod.ext (Prod.ext rfl h₁.symm) (Prod.ext h₂.symm rfl)
  refine ⟨f,g,b,fun _ => rfl,fun _ => rfl,?_,hπ⟩
  apply ContinuousMap.ext
  intro s
  change F s.val = launch b + (J g) s
  rw [hj,hb]
  have hg : Continuous (pathExtend g) := g.continuous.comp continuous_projIcc
  have he (x : ℝ) (hx : x ∈ uIcc (0:ℝ) s.val) : HasDerivAt F (pathExtend g x) x := by
    rw [uIcc_of_le s.property.1] at hx
    have hy : x ∈ Icc (0:ℝ) π := ⟨hx.1,hx.2.trans s.property.2⟩
    rw [arc_extend_value g ⟨x,hy⟩]
    exact hd x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he (hg.intervalIntegrable _ _)]
  abel

theorem NewtonBalance.arc_physical {J : ArcPath →L[ℝ] ArcPath}
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    {e t : ℝ} {u : XY → XY} (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (hu : ContDiff ℝ 2 u)
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    {r : ℝ} (hr : r ∈ Ioc (3/2:ℝ) 2) :
    ∃ f g : ArcPath, ∃ b : XY, (∀ s, f s = arcOrbit u r s) ∧
      (∀ s, g s = arcRhs e t r u (f s)) ∧ f = arcLaunch b + J g ∧ arcGate f = 0 := by
  let X := deform u
  let F := fun s => (X (turnXY s (r,0)),velocity X (turnXY s (r,0)))
  have hx : ContDiff ℝ 2 X := contDiff_id.add hu
  have hr' : r ∈ Ioc (0:ℝ) 2 := ⟨by linarith [hr.1],hr.2⟩
  have ht (s : ℝ) := turned_mem hr' s
  have hd (s : ℝ) : HasDerivAt (fun v => X (turnXY v (r,0))) (velocity X (turnXY s (r,0))) s :=
    (turnD_lap (hx.fst.of_le (by norm_num)) r s).prodMk (turnD_lap (hx.snd.of_le (by norm_num)) r s)
  have hg := arc_gates hu hm hr'
  change gate (X (turnXY 0 (r,0)),deriv (fun v => X (turnXY v (r,0))) 0) = 0 ∧
    gate (X (turnXY π (r,0)),deriv (fun v => X (turnXY v (r,0))) π) = 0 at hg
  rw [(hd 0).deriv,(hd π).deriv] at hg
  refine integral_arc hj (F := F) (G := arcRhs e t r u) ?_ ?_ hg.1 hg.2
  · intro s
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
  · intro s
    obtain ⟨_,hc⟩ := hb.1
    have hs : 3/2 < rad (turnXY s (r,0)) := by
      rw [rad_turnXY]
      simpa [rad,Real.sqrt_sq hr'.1.le] using hr.1
    have ha := (collarAccel_smooth hc he (ht s) hs t r).continuousAt
    exact continuousAt_snd.prodMk (ha.comp (f := Prod.fst) (x := F s) continuousAt_fst)

end Dust.Spectral
