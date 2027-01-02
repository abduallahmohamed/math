import Ring.FreeJoint
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 4096
variable {s ε : ℝ} {Y : XY → XY} {hs : 3/2 < s-1} {bb : 1 < s-1} {k : 1 < s}
    {z : StateAt k}
    {W : FreeState bb → XY → XY} {v : FreeState bb → Motion hs}
    {φ : FreeState bb → SourceArray hs 8} {K : FreeState bb → DiskVector k}

theorem joint_to_slice {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {G : C → A} (hg : Continuous G)
    {T : A → B} (ht : Continuous T) {f : ℝ × A × ℝ → D} {g : ℝ × B × ℝ → D}
    {p : ℝ × C × ℝ} {w : ℝ × B × ℝ} (he : (p.1,T (G p.2.1),p.2.2) = w)
    (hc : ∀ᶠ y in 𝓝 ((p.1,G p.2.1,p.2.2),w),
      y.1.1 = y.2.1 → y.1.2.2 = y.2.2.2 → T y.1.2.1 = y.2.2.1 → g y.2 = f y.1) :
    ∀ᶠ y in 𝓝 p, ∀ᶠ a in 𝓝 (G y.2.1), g (y.1,T a,y.2.2) = f (y.1,a,y.2.2) := by
  subst w
  let F := fun y : ℝ × A × ℝ => (y,(y.1,T y.2.1,y.2.2))
  have hF : Continuous F := continuous_id.prodMk (continuous_fst.prodMk
    ((ht.comp continuous_snd.fst).prodMk continuous_snd.snd))
  have H := (hF.tendsto (p.1,G p.2.1,p.2.2)).eventually hc
  have hu : Continuous (fun y : ℝ × C × ℝ => (y.1,G y.2.1,y.2.2)) :=
    continuous_fst.prodMk ((hg.comp continuous_snd.fst).prodMk continuous_snd.snd)
  filter_upwards [(hu.tendsto p).eventually H.eventually_nhds] with y hy
  have hi : Continuous (fun a : A => (y.1,a,y.2.2)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  filter_upwards [(hi.tendsto (G y.2.1)).eventually hy] with a ha
  exact ha rfl rfl rfl

theorem slice_compare_of_joint {t : ℝ} {bc : 1 < t-1} {l : 1 < t} {L : FreeState bc → DiskVector l}
    (h : t ≤ s) {w : StateAt l}
    (hgraph : freeLower bb bc h (graphInput bb z.1) = graphInput bc w.1) (htime : z.2 = w.2)
    (hc : ∀ᶠ y in 𝓝 (freeState bb (0,z),freeState bc (0,w)),
      y.1.1 = y.2.1 → y.1.2.2 = y.2.2.2 → freeLower bb bc h y.1.2.1 = y.2.2.1 →
      L y.2 = lowerVector k l h (K y.1)) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ᶠ q in 𝓝 (graphInput bb y.2.1),
      L (y.1,freeLower bb bc h q,y.2.2) = lowerVector k l h (K (y.1,q,y.2.2)) := by
  exact joint_to_slice (p := ((0:ℝ),z)) (w := freeState bc (0,w))
    (f := fun x => lowerVector k l h (K x)) (g := L)
    (graphInput_smooth bb).continuous (freeLower bb bc h).continuous
    (Prod.ext rfl (Prod.ext hgraph htime)) hc

end Dust.Spectral.Spatial
