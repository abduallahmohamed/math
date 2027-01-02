import Ring.LapGraph
import Ring.LapReflection
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set Metric
namespace Dust.Spectral
variable {a s : ℝ} {U : XY → XY}
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma plane_pair_finite {hs : 1 < s} (hp : PlanePair hs U)
    (n : ℕ) (hn : 1 < s-n) : ContDiff ℝ n U :=
  (hp.1.finite n hn).prodMk (hp.2.finite n hn)

lemma plane_label_order {f : XY → ℝ} (k : ℕ) {hs : 1 < s} (ha : 1 < a)
    (hl : a+2*k ≤ s) (hp : PlaneValue hs f) : PlaneValue ha (labelLap^[k] f) := by
  induction k generalizing s f with
  | zero =>
    obtain ⟨x,hx⟩ := hp
    have h : a ≤ s := by simpa using hl
    exact ⟨(inclusion h (x,0)).1,fun p => (lower_embed ha hs h (x,0) _).trans (hx p)⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hl
    have ht : 1 < s-1-1 := by linarith [(Nat.cast_nonneg (α:=ℝ) k)]
    have hf : ContDiff ℝ 2 f := by
      simpa using hp.finite 2 (by push_cast; linarith)
    obtain ⟨x,hx⟩ := plane_realize hp
    obtain ⟨y,hy,_⟩ := hx.label_lap ht hf
    rw [Function.iterate_succ_apply]
    exact ih (hs:=ht) (by linarith) hy.plane

lemma lap_restrict (k : ℕ) {hs : 1 < s} (ha : 1 < a)
    (hl : a+2*k ≤ s) (hp : PlanePair hs U) :
    ∃ V : DiskVector ha, EqOn (labelPair k U) (vectorValue ha V) (closedRegion 2) := by
  have h₁ := plane_label_order k ha hl hp.1
  have h₂ := plane_label_order k ha hl hp.2
  obtain ⟨A,_,hA⟩ := shift_scalar_orders ha ha 0 (by simp) h₁
  obtain ⟨B,_,hB⟩ := shift_scalar_orders ha ha 0 (by simp) h₂
  refine ⟨(A 0,B 0),?_⟩
  intro x hx
  have ha' := hA 0 x hx
  have hb' := hB 0 x hx
  rw [add_zero] at ha' hb'
  exact Prod.ext ha'.symm hb'.symm

lemma closed_disk_eq {F G : XY → XY} (hf : Continuous F) (hg : Continuous G)
    (he : ∀ x, rad x < 2 → F x = G x) : EqOn F G (closedRegion 2) := by
  have hh : ball (0:Plane) 2 ⊆ {p | (F ∘ Finite.xy) p = (G ∘ Finite.xy) p} := by
    intro p hp
    apply he
    rwa [xy_rad_eq_norm,← dist_zero_right,← mem_ball]
  have hc := closure_minimal hh (isClosed_eq (hf.comp Finite.xy.continuous)
    (hg.comp Finite.xy.continuous))
  rw [closure_ball _ (by norm_num)] at hc
  intro x hx
  obtain ⟨p,rfl⟩ := Finite.xy.surjective x
  exact hc ((in_disk p).mp hx)

lemma extended_accel_disk {h : 1 < a} (ha : 1 < a-2) (z : motionGraph h)
    (he : ExtendedMotion h (vectorValue h z.val.1) U) :
    EqOn (arcSecond U) (vectorValue h z.val.2) (closedRegion 2) := by
  apply closed_disk_eq (plane_pair_finite he.2.2.2.2.1 0 (by simpa using h)).continuous
    (vector_finite h 0 (by simpa using h) _).continuous
  intro x hx
  have hv : U =ᶠ[𝓝 x] vectorValue h z.val.1 := by
    filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact he.1 ((arc_disk (by norm_num)).mpr (le_of_lt hy))
  rw [arc_second_eq hv,arcSecond]
  have ht : turnAccel (deform (vectorValue h z.val.1)) x = vectorValue h z.val.2 x - x :=
    graph_turnD ha z x ((arc_disk (by norm_num)).mpr hx.le)
  rw [ht,sub_add_cancel]
end Dust.Spectral
