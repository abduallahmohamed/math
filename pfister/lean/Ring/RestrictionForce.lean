import Ring.DiskParameters

noncomputable section
open Dust.Finite Set MeasureTheory Filter Topology
namespace Dust.Spectral
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
variable {r : ℝ} {n : ℕ}


/-- Named spaces keep Lean from repeatedly unfolding the Sobolev and projection instances. -/
def DiskInput (hr : 1 < r-1) := DiskParams hr
def DiskOutput (hr : 1 < r) := DiskVector hr
instance (hr : 1 < r-1) : NormedAddCommGroup (DiskInput hr) := inferInstanceAs (NormedAddCommGroup (DiskParams hr))
instance (hr : 1 < r-1) : NormedSpace ℝ (DiskInput hr) := inferInstanceAs (NormedSpace ℝ (DiskParams hr))
instance (h : 1 < r) : NormedAddCommGroup (DiskOutput h) := inferInstanceAs (NormedAddCommGroup (DiskVector h))
instance (h : 1 < r) : NormedSpace ℝ (DiskOutput h) := inferInstanceAs (NormedSpace ℝ (DiskVector h))
instance (hr : 1 < r-1) : CompleteSpace (DiskInput hr) := inferInstanceAs (CompleteSpace (DiskParams hr))
instance (h : 1 < r) : CompleteSpace (DiskOutput h) := inferInstanceAs (CompleteSpace (DiskVector h))
def liftP (hr : 1 < r-1) : DiskInput hr →L[ℝ] ForceParam := liftParams hr
def readP (h : 1 < r) : Pair →L[ℝ] DiskOutput h := readVector h

def diskArgs (hr : 1 < r-1) (x : DiskInput hr) : DiskParams hr := x
def diskResult (h : 1 < r) (x : DiskOutput h) : DiskVector h := x

def planeRing (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) (e : ThinIndex) :=
  recover hr hn ∘ responseRing hr (show r-1 ≤ 2*n by linarith) A e.property

def planeFlat (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) :=
  recover hr hn ∘ responseFlat hr (show r-1 ≤ 2*n by linarith) A

def restrictedRing (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) (e : ThinIndex) :=
  readP (show 1 < r by linarith) ∘ planeRing hr hn A e ∘ liftP hr

def restrictedFlat (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) :=
  readP (show 1 < r by linarith) ∘ planeFlat hr hn A ∘ liftP hr

private lemma through {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] ForceParam) (L : Pair →L[ℝ] F) {f : ForceParam → Pair} (x : E)
    (hf : ContDiffAt ℝ 1 f (T x)) : ContDiffAt ℝ 1 (L ∘ f ∘ T) x :=
  L.contDiff.contDiffAt.comp _ (hf.comp x T.contDiff.contDiffAt)

lemma restricted_c1 (hr : 1 < r-1) (hn : r ≤ 2*n) (A : ℝ) :
    let h : 1 < r := by linarith
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ x : DiskInput hr, ‖(diskArgs hr x).1‖ < η → ‖(diskArgs hr x).2‖ < A →
      let F := restrictedRing hr hn A ⟨e,he⟩
      let G := restrictedFlat hr hn A
      let u := vectorValue h (diskArgs hr x).1
      let w := weightValue hr (diskArgs hr x).2
      ContDiffAt ℝ 1 F x ∧ ContDiffAt ℝ 1 G x ∧
      DiskForceEq h (diskResult h (F x)) u w (radialPart e 1 0) (radialPart e 0 1) ∧
      DiskForceEq h (diskResult h (G x)) u w (flatPart 1 0) (flatPart 0 1) := by
  intro h
  obtain ⟨η,hη,hc⟩ := disk_c1 hr hn A
  refine ⟨η,hη,?_⟩
  filter_upwards [hc] with e he
  obtain ⟨hi,hs⟩ := he
  refine ⟨hi,?_⟩
  intro x hx hw
  obtain ⟨hf,hg,ha⟩ := hs (liftP hr x) hx hw
  obtain ⟨hu,hv⟩ := ha (lift_shape hr (diskArgs hr x)) (lift_weight hr (diskArgs hr x)) (weight_support hr (diskArgs hr x).2)
  exact ⟨through (E := DiskInput hr) (F := DiskOutput h) (liftP hr) (readP h) x hf,
    through (E := DiskInput hr) (F := DiskOutput h) (liftP hr) (readP h) x hg,
    read_agrees hu,read_agrees hv⟩

theorem restricted_limit (hr : 1 < r-1) (hn : r ≤ 2*n) {A : ℝ} (hA : 0 < A) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : DiskInput hr, ‖(diskArgs hr x).1‖ < η → ‖(diskArgs hr x).2‖ < A →
      RestrictedJetLimit (restrictedRing hr hn A) (restrictedFlat hr hn A) x := by
  obtain ⟨a,ha,hc⟩ := disk_c1 hr hn A
  obtain ⟨b,hb,hl⟩ := disk_limit hr hn hA
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro x hx hw
  obtain ⟨xa,xb⟩ := lt_min_iff.mp hx
  have h : 1 < r := by linarith
  refine jet_restrict (E := DiskInput hr) (F := DiskOutput h)
    (f := planeRing hr hn A) (g := planeFlat hr hn A) (x := x)
    (liftP hr) (readP h) (hl (liftP hr x) xb hw) ?_
  have hs : ∀ᶠ y in 𝓝 (liftP hr x), ‖y.1‖ < a ∧ ‖y.2‖ < A :=
    (continuous_fst.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖(liftP hr x).1‖ < a from xa))).and
      (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
        (show ‖(liftP hr x).2‖ < A from hw)))
  refine ⟨_,hs,?_⟩
  filter_upwards [hc] with e he
  obtain ⟨_,hd⟩ := he
  intro _ y hy
  obtain ⟨hf,hg,_⟩ := hd y hy.1 hy.2
  exact ⟨hf.differentiableAt one_ne_zero,hg.differentiableAt one_ne_zero⟩
end Dust.Spectral
