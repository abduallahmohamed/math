import Ring.ForceNeighborhood

noncomputable section
open Dust.Finite Real Filter Topology Metric
open scoped ContDiff
namespace Dust.Spectral

def collar (p : XY) := smoothTransition (5 - (p.1^2+p.2^2))
def trim (u : XY → XY) (p : XY) := collar p • u p

lemma collar_smooth : ContDiff ℝ ∞ collar :=
  smoothTransition.contDiff.comp (f := fun p : XY => 5 - (p.1^2+p.2^2)) (by fun_prop)

lemma trim_disk (u : XY → XY) {p : XY} (hp : p ∈ closedRegion 2) : trim u p = u p := by
  change p.1^2+p.2^2 ≤ 2^2 at hp
  have h : collar p = 1 := smoothTransition.one_of_one_le (by linarith)
  rw [trim,h,one_smul]

lemma trim_band (u : XY → XY) (p : XY) (hp : fderiv ℝ diskCutoff p ≠ 0) :
    trim u p = 0 := by
  have hc : Continuous (fun q : XY => q.1^2+q.2^2) := by fun_prop
  have h₁ : 5 ≤ p.1^2+p.2^2 := by
    by_contra! h
    have he : diskCutoff =ᶠ[𝓝 p] (fun _ => (1:ℝ)) := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with q hq
      exact smoothTransition.one_of_one_le (by linarith)
    exact hp (by simp [he.fderiv_eq (𝕜 := ℝ)])
  have hz : collar p = 0 := smoothTransition.zero_of_nonpos (by linarith)
  rw [trim,hz,zero_smul]

lemma collar_coord {r : ℝ} (hr : 1 < r) :
    ∃ a : Coeff, ∀ p, sobolevEmbed hr a p = (collar (xy p) : ℂ) := by
  apply smooth_coord hr
  · exact Complex.ofRealCLM.contDiff.comp (collar_smooth.comp xy.contDiff)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 3)
    intro p hp
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    have h : collar (xy p) = 0 := smoothTransition.zero_of_nonpos (by rw [xy_norm_sq]; nlinarith)
    exact hp (by simp [h])

def trimOp {r : ℝ} (hr : 1 < r) : Op :=
  let L := strongMul hr (collar_coord hr).choose
  L.prodMap L

theorem trim_rep {r : ℝ} {hr : 1 < r-1} {u : XY → XY} {x : Pair}
    (hx : ShapeRep hr u x) :
    ShapeRep hr (trim u) (trimOp (show 1 < r by linarith) x) := by
  have h : 1 < r := by linarith
  intro p
  let L := strongMul h (collar_coord h).choose
  change sobolevEmbed h (L x.1) p = _ ∧ sobolevEmbed h (L x.2) p = _
  simp only [L,strongMul_apply,(collar_coord h).choose_spec,(hx p).1,(hx p).2,
    trim,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.ofReal_mul,true_and]

end Dust.Spectral
