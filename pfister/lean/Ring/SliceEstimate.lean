import Ring.SourceSlice

open Dust.Finite MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Dust.Spectral

def DiskSmooth (f : XY × XY → ℝ) :=
  ∀ p : XY × XY, p.2 ∈ closedRegion 2 → ContDiffAt ℝ ∞ f p

variable {f g : XY × XY → ℝ} {y : XY}

lemma disk_target (hf : DiskSmooth f) (hy : y ∈ closedRegion 2) (n : ℕ) (x : XY) :
    iteratedFDeriv ℝ n (fun a => f (a,y)) x = targetMap n (iteratedFDeriv ℝ n f (x,y)) := by
  classical
  have eq : avgField (Measure.dirac y) f = fun a => f (a,y) := by
    funext a
    rw [avgField, setIntegral_dirac, ite_eq_left hy]
  rw [← eq, avg_orders hf, setIntegral_dirac, ite_eq_left hy]

lemma disk_step (hf : DiskSmooth f) (v : XY) : DiskSmooth (SliceRegular.step f v) := by
  intro p hp
  exact ((hf p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

def slot (v : XY) := ContinuousLinearMap.apply ℝ ℝ ((0,v) : XY × XY)

lemma step_bound (hf : DiskSmooth f) (hg : DiskSmooth g) (v : XY) (n : ℕ)
    {p : XY × XY} (hp : p.2 ∈ closedRegion 2) :
    ‖iteratedFDeriv ℝ n (SliceRegular.step f v) p -
      iteratedFDeriv ℝ n (SliceRegular.step g v) p‖ ≤
      ‖slot v‖ * ‖iteratedFDeriv ℝ (n+1) f p - iteratedFDeriv ℝ (n+1) g p‖ := by
  have hd : ContDiffAt ℝ ∞ (f-g) p := (hf p hp).sub (hg p hp)
  have eq : slot v ∘ fderiv ℝ (f-g) =ᶠ[𝓝 p]
      SliceRegular.step f v - SliceRegular.step g v := by
    filter_upwards [(hf p hp).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) |>.eventually (by simp),
      (hg p hp).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) |>.eventually (by simp)] with z hz hz'
    rw [Function.comp_apply, fderiv_sub (hz.differentiableAt (by simp))
      (hz'.differentiableAt (by simp))]
    rfl
  have h := (slot v).norm_iteratedFDeriv_comp_left (n := n)
    (hd.fderiv_right (m := ∞) (by simp)) (by simp)
  rw [(eq.iteratedFDeriv ℝ n).eq_of_nhds, norm_iteratedFDeriv_fderiv,
    iteratedFDeriv_sub_apply ((disk_step hf v p hp).of_le (by simp))
      ((disk_step hg v p hp).of_le (by simp)),
    iteratedFDeriv_sub_apply ((hf p hp).of_le (by simp)) ((hg p hp).of_le (by simp))] at h
  exact h

lemma disk_target_bound (hf : DiskSmooth f) (hg : DiskSmooth g)
    (hy : y ∈ sourceOpen) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (SliceRegular.pull f y - SliceRegular.pull g y) x‖ ≤
    ‖targetMap n‖ * ‖iteratedFDeriv ℝ n f (xy x,y) - iteratedFDeriv ℝ n g (xy x,y)‖ *
      ‖(xy : Plane →L[ℝ] XY)‖ ^ n := by
  have hy' : y ∈ closedRegion 2 := by
    change y.1^2+y.2^2 ≤ (2:ℝ)^2
    norm_num
    exact le_of_lt hy
  have ha {k : XY × XY → ℝ} (hk : DiskSmooth k) : ContDiff ℝ ∞ (fun p => k (p,y)) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (hk (p,y) hy').comp p (contDiffAt_id.prodMk contDiffAt_const)
  let u := fun p => f (p,y)
  let v := fun p => g (p,y)
  have h : ContDiff ℝ ∞ (u-v) := (ha hf).sub (ha hg)
  have he : SliceRegular.pull f y - SliceRegular.pull g y =
      fun x : Plane => (↑((u-v) (xy x)) : ℂ) := by ext; simp [SliceRegular.pull,u,v]
  rw [he]
  apply (plane_bound n (u-v) h x).trans
  unfold u v
  rw [iteratedFDeriv_sub ((ha hf).of_le (by simp)) ((ha hg).of_le (by simp)),
    Pi.sub_apply, disk_target hf hy', disk_target hg hy', ← map_sub]
  exact mul_le_mul_of_nonneg_right ((targetMap n).le_opNorm _) (by positivity)
end Dust.Spectral
