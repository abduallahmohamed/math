import Ring.AngleAverage
import Ring.AngleIdentity
import Ring.AngleSmooth
import Ring.PhysicalField

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Dust.Finite

theorem avg_force {e : ℝ} (he : 0 < e) (a b : ℝ) (p : SpacePair) :
    angleAvg (angleKernel a b) e p = force e (1+e*p.1) a b p.2.1 p.2.2 := by
  rw [← zoom_integral he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h := mul_pos he (show 0 < t from ht)
  by_cases hu : e*t ≤ 1
  · rw [zoom, indicator_of_mem (show e*t ∈ Ioc (0:ℝ) 1 from ⟨h,hu⟩), angle_identity he]
    simp [angleTerm,hu]
  · rw [zoom, indicator_of_notMem (show e*t ∉ Ioc (0:ℝ) 1 from fun h => hu h.2)]
    simp [angleTerm,hu]

theorem avg_flat {a b : ℝ} (hu : a^2+b^2 ≤ 1) {p : SpacePair} (hp : p ∈ away) :
    angleAvg (angleKernel a b) 0 p = (a*p.2.1+b*p.2.2)/(p.2.1^2+p.2.2^2) := by
  have h : AngleRegular away (angleKernel a b) := fun _ hq _ hx => angle_smooth a b hq hx
  apply tendsto_nhds_unique (h.limit away_open hp (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝[>] 0) from tendsto_id)
    (tendsto_const_nhds (x := p)))
  apply (force_limit (s := p.1) hu hp.2.2).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (avg_force he a b p).symm

def pairData (r : XY × XY) : SpacePair := (r.2.1,r.1.1-r.2.1,r.1.2-r.2.2)
def pairDomain := pairData ⁻¹' away
lemma pair_open : IsOpen pairDomain := away_open.preimage (by unfold pairData; fun_prop)

def flatPair (a b : ℝ) (r : XY × XY) :=
  (a*(r.1.1-r.2.1)+b*(r.1.2-r.2.2))/((r.1.1-r.2.1)^2+(r.1.2-r.2.2)^2)

lemma angleAvg_mul (a b e : ℝ) (k : XY × XY → ℝ) (y : XY × XY) :
    angleAvg (fun q r => k r * angleKernel a b q (pairData r)) e y =
      k y * angleAvg (angleKernel a b) e (pairData y) := by
  unfold angleAvg
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold angleTerm
  split_ifs <;> simp [mul_left_comm]

theorem weighted_orders {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {E : ι → ℝ} {P : ι → XY × XY} {p : XY × XY}
    (k : XY × XY → ℝ) (hk : ContDiff ℝ ∞ k)
    {a b : ℝ} (hu : a^2+b^2 ≤ 1) (hp : p ∈ pairDomain)
    (he : Tendsto E l (𝓝[>] 0)) (hx : Tendsto P l (𝓝 p)) (n : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ n
      (fun r : XY × XY => k r * sample id (radialPart (E i) a b) r.2 r.1) (P i)) l
      (𝓝 (iteratedFDeriv ℝ n (fun r => k r * flatPair a b r) p)) := by
  let f := fun q r => k r * angleKernel a b q (pairData r)
  have h : AngleRegular pairDomain f := by
    intro q hq y hy
    apply ((hk.comp (contDiff_snd (E := Angular))).contDiffAt).mul
    exact (angle_smooth a b hq (show pairData y ∈ away from hy)).comp
      (f := fun r : Angular × XY × XY => (r.1,pairData r.2)) (q,y) (by unfold pairData; fun_prop)
  have hf : angleAvg f 0 =ᶠ[𝓝 p] fun r => k r * flatPair a b r :=
    (pair_open.eventually_mem hp).mono fun y hy => (angleAvg_mul a b 0 k y).trans
      (congrArg (k y * ·) (avg_flat hu (show pairData y ∈ away from hy)))
  rw [← (hf.iteratedFDeriv ℝ n).eq_of_nhds]
  apply (h.all_orders pair_open hp he hx n).congr'
  filter_upwards [he.eventually self_mem_nhdsWithin] with i hi
  have eq : angleAvg f (E i) = fun r : XY × XY => k r * sample id (radialPart (E i) a b) r.2 r.1 :=
    funext fun y => (angleAvg_mul a b _ k y).trans
      (congrArg (k y * ·) (avg_force hi a b (pairData y)))
  rw [eq]
theorem pair_orders {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {E : ι → ℝ} {P : ι → XY × XY} {p : XY × XY}
    {a b : ℝ} (hu : a^2+b^2 ≤ 1) (hp : p ∈ pairDomain)
    (he : Tendsto E l (𝓝[>] 0)) (hx : Tendsto P l (𝓝 p)) (n : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ n
      (fun r : XY × XY => sample id (radialPart (E i) a b) r.2 r.1) (P i)) l
      (𝓝 (iteratedFDeriv ℝ n (flatPair a b) p)) := by
  simpa only [one_mul] using weighted_orders (fun _ => 1) contDiff_const hu hp he hx n
end Dust.Finite
