import Ring.BandLimit

open Dust.Finite Filter Set Topology Metric
open scoped SchwartzMap ContDiff
noncomputable section
namespace Dust.Spectral

def sourceOpen := {y : XY | y.1^2+y.2^2 < 4}

lemma source_open : IsOpen sourceOpen := isOpen_lt (by fun_prop) continuous_const

def Joint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : XY × XY → F) :=
  ∀ p : XY × XY, p.2 ∈ sourceOpen → ContDiffAt ℝ ∞ f p

theorem Joint.left {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : XY × XY → F} (hf : Joint f) :
    Joint (fun p => fderiv ℝ (fun x => f (x,p.2)) p.1) := by
  intro p hp
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun r : XY × XY => fun x => f (x,r.2)))
      (p,p.1) :=
    (hf p hp).comp (f := fun r : (XY × XY) × XY => (r.2,r.1.2)) (p,p.1) (by fun_prop)
  exact h.fderiv contDiffAt_fst (by simp)

theorem Joint.orders {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : XY × XY → F} (hf : Joint f) (n : ℕ) (p : XY × XY) (hp : p.2 ∈ sourceOpen) :
    ContinuousAt (fun r : XY × XY => iteratedFDeriv ℝ n (fun x => f (x,r.2)) r.1) p := by
  induction n generalizing F with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ XY F).symm.continuous.continuousAt.comp
      (hf p hp).continuousAt
  | succ n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ n XY F).symm.continuous.continuousAt.comp
      (ih hf.left)

structure SliceRegular (f : XY × XY → ℝ) : Prop where
  smooth : Joint f
  zero : ∀ x y : XY, 9 < x.1^2+x.2^2 → f (x,y) = 0

set_option maxHeartbeats 900000
namespace SliceRegular
variable {f : XY × XY → ℝ} (h : SliceRegular f)

def pull (f : XY × XY → ℝ) (y : XY) (x : Plane) : ℂ := ↑(f (xy x,y))

include h in
lemma off (y : XY) (x : Plane) (hx : 3 < ‖x‖) : pull f y x = 0 := by
  have he : 9 < (xy x).1^2 + (xy x).2^2 := by rw [xy_norm_sq]; nlinarith
  simp [pull,h.zero _ _ he]

include h in
lemma slice_smooth {y : XY} (hy : y ∈ sourceOpen) :
    ContDiff ℝ ∞ (fun x => f (x,y)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (h.smooth (x,y) hy).comp x (contDiffAt_id.prodMk contDiffAt_const)

def test (h : SliceRegular f) (y : XY) : 𝓢(Plane,ℂ) := by
  classical
  by_cases hy : y ∈ sourceOpen
  · have hg : ContDiff ℝ ∞ (pull f y) :=
      Complex.ofRealCLM.contDiff.comp ((h.slice_smooth hy).comp xy.contDiff)
    have hc : HasCompactSupport (pull f y) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 3)
      intro p hp
      rw [mem_closedBall,dist_zero_right]
      exact le_of_not_gt (fun hn => hp (h.off y p hn))
    exact hc.toSchwartzMap hg
  · exact 0

lemma test_eq {y : XY} (hy : y ∈ sourceOpen) :
    (⇑(h.test y)) = pull f y := by
  unfold test
  rw [dite_eq_left hy]
  rfl

include h in
lemma close {y : XY} (hy : y ∈ sourceOpen) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ closedBall (0 : Plane) 3,
      ‖iteratedFDeriv ℝ n (fun a => f (a,z)) (xy x) -
        iteratedFDeriv ℝ n (fun a => f (a,y)) (xy x)‖ < δ := by
  let G := fun p : XY × XY => iteratedFDeriv ℝ n (fun a => f (a,p.2)) p.1
  let S := {r : Plane × XY | ‖G (xy r.1,r.2) - G (xy r.1,y)‖ < δ}
  have hs : closedBall (0:Plane) 3 ×ˢ {y} ⊆ interior S := by
    rintro ⟨x,z⟩ ⟨_,hz⟩
    change z = y at hz
    subst z
    have c : ContinuousAt G (xy x,y) := h.smooth.orders n _ hy
    have c₁ : ContinuousAt (fun r : Plane × XY => G (xy r.1,r.2)) (x,y) :=
      c.comp (x := (x,y)) (g := G) (f := fun r : Plane × XY => (xy r.1,r.2)) ((xy.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
    have c₂ : ContinuousAt (fun r : Plane × XY => G (xy r.1,y)) (x,y) :=
      c.comp (x := (x,y)) (g := G) (f := fun r : Plane × XY => (xy r.1,y)) ((xy.continuous.comp continuous_fst).prodMk continuous_const).continuousAt
    exact mem_interior_iff_mem_nhds.mpr ((c₁.sub c₂).norm.eventually
      (gt_mem_nhds (by simpa using hd)))
  obtain ⟨A,B,_,hb,ha,hb',hs'⟩ :=
    generalized_tube_lemma (isCompact_closedBall _ _) isCompact_singleton isOpen_interior hs
  filter_upwards [hb.mem_nhds (singleton_subset_iff.mp hb')] with z hz
  exact fun x hx => interior_subset (hs' (show (x,z) ∈ A ×ˢ B from ⟨ha hx,hz⟩))

theorem test_cont {y : XY} (hy : y ∈ sourceOpen) : ContinuousAt h.test y := by
  have hs : ∀ᶠ z in 𝓝 y, ∀ p : Plane, 3 < ‖p‖ → (h.test z - h.test y) p = 0 := by
    filter_upwards [source_open.mem_nhds hy] with z hz
    intro p hp
    change h.test z p - h.test y p = 0
    rw [h.test_eq hz,h.test_eq hy,h.off z p hp,h.off y p hp,sub_zero]
  suffices ht : Tendsto (fun z => h.test z - h.test y) (𝓝 y) (𝓝 0) by
    simpa [ContinuousAt] using ht.add_const (h.test y)
  apply compact_limit _ hs
  intro n δ hd
  let C := ‖(xy : Plane →L[ℝ] XY)‖ ^ n
  have hc : 0 ≤ C := by unfold C; positivity
  filter_upwards [source_open.mem_nhds hy,hs,h.close hy n
      (show 0 < δ/(C+1) by positivity)] with z hz ho hb
  intro p
  by_cases hp : p ∈ closedBall (0 : Plane) 3
  · let a := fun x => f (x,z)
    let b := fun x => f (x,y)
    have ha : ContDiff ℝ ∞ a := h.slice_smooth hz
    have hb' : ContDiff ℝ ∞ b := h.slice_smooth hy
    have eq : ⇑(h.test z - h.test y) = fun x : Plane => (↑((a-b) (xy x)) : ℂ) := by
      funext x
      change h.test z x - h.test y x = _
      rw [h.test_eq hz,h.test_eq hy]
      simp [pull,a,b]
    rw [eq]
    apply (plane_bound n (a-b) (ha.sub hb') p).trans
    rw [iteratedFDeriv_sub (ha.of_le (by simp)) (hb'.of_le (by simp)), Pi.sub_apply]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans ((lt_div_iff₀ (by positivity : 0 < C+1)).mp (hb p hp)).le
  · rw [mem_closedBall,dist_zero_right,not_le] at hp
    have hz' : ⇑(h.test z - h.test y) =ᶠ[𝓝 p] (0 : Plane → ℂ) :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hp)).mono ho
    rw [(hz'.iteratedFDeriv ℝ n).eq_of_nhds]
    simp [hd.le]

end SliceRegular
end Dust.Spectral
