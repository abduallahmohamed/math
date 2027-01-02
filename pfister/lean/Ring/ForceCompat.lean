import Ring.LowerInput
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 4096

def physicalGravity (ba : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) :=
  restrictedRing ba hn (referenceCap ba) e

lemma physical_near (ba : 1 < a-1) (hn : a ≤ 2*n) :
    let ha : 1 < a := by linarith
    ∃ W ∈ 𝓝 (referenceInput ba), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ hi : e ∈ Ioc (0:ℝ) (1/24), ∀ z ∈ W,
      let F := physicalGravity ba hn ⟨e,hi⟩
      ContDiffAt ℝ ∞ F z ∧ DiskForceEq ha (diskResult ha (F z))
        (vectorValue ha (diskArgs ba z).1) (weightValue ba (diskArgs ba z).2)
        (radialPart e 1 0) (radialPart e 0 1) := by
  intro ha
  obtain ⟨s,hs,hd⟩ := reference_near ba hn
  obtain ⟨η,hη,hc⟩ := smooth_restriction ba hn (referenceCap ba)
  have hp := (liftP ba).continuous
  have h1 : ‖(liftP ba (referenceInput ba)).1‖ < η := reference_zero ba hη
  have h2 : ‖(liftP ba (referenceInput ba)).2‖ < referenceCap ba := reference_cap ba
  refine ⟨_,inter_mem hs (inter_mem ((hp.fst.norm.tendsto _).eventually (gt_mem_nhds h1))
    ((hp.snd.norm.tendsto _).eventually (gt_mem_nhds h2))),?_⟩
  filter_upwards [hc,hd] with e he hf
  exact fun hi z hz => ⟨(he hi z hz.2.1 hz.2.2).1,(hf hi z hz.1).2.2⟩

def CompatibleGravity (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ThinIndex) (x : DiskInput ba) : Prop :=
  let ha : 1 < a := by linarith
  let hb : 1 < b := by linarith
  let F := physicalGravity ba hn e
  let G := physicalGravity bb hm e
  let L := lowerInput ba bb h
  ContDiffAt ℝ ∞ F x ∧ ContDiffAt ℝ ∞ G (L x) ∧
    ∀ᶠ y in 𝓝 x, G (L y) = lowerField ha hb h (F y)

lemma force_match (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ (x : DiskInput ba) (y : DiskInput bb) (A : DiskOutput ha) (B : DiskOutput hb)
      (U V : XY → Scalar),
      y = lowerInput ba bb h x →
      DiskForceEq ha (diskResult ha A) (vectorValue ha (diskArgs ba x).1)
        (weightValue ba (diskArgs ba x).2) U V →
      DiskForceEq hb (diskResult hb B) (vectorValue hb (diskArgs bb y).1)
        (weightValue bb (diskArgs bb y).2) U V →
      B = lowerField ha hb h A := by
  intro ha hb x y A B U V hy hA hB
  have hw : weightValue bb (diskArgs bb y).2 = weightValue ba (diskArgs ba x).2 := by
    rw [hy]
    exact lower_weight_value ba bb (by linarith) (diskArgs ba x).2
  have hv : (diskArgs bb y).1 = lowerVector ha hb h (diskArgs ba x).1 := by rw [hy]; rfl
  rw [hw,hv] at hB
  exact (lower_force ha hb h (d:=(diskArgs ba x).1) hA hB).symm

lemma local_compat {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {x : E} {y : F} (L : E → F) (hl : Continuous L) (he : L x = y)
    (P : ThinIndex → E → Prop) (Q : ThinIndex → F → Prop)
    (R : ThinIndex → E → Prop)
    (hp : ∃ S ∈ 𝓝 x, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ hi : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ S, P ⟨e,hi⟩ z)
    (hq : ∃ T ∈ 𝓝 y, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ hi : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ T, Q ⟨e,hi⟩ z)
    (hc : ∀ e z, (∀ᶠ w in 𝓝 z, P e w ∧ Q e (L w)) → R e z) :
    ∃ W ∈ 𝓝 x, ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ hi : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ W, R ⟨e,hi⟩ z := by
  obtain ⟨S,hS,hs⟩ := hp
  obtain ⟨T,hT,ht⟩ := hq
  rw [← he] at hT
  have hW := inter_mem hS (hl.continuousAt.preimage_mem_nhds hT)
  refine ⟨_,interior_mem_nhds.mpr hW,?_⟩
  filter_upwards [hs,ht] with e es et
  intro hi z hz
  apply hc
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with w hw
  exact ⟨es hi w hw.1,et hi (L w) hw.2⟩

def PhysicalAt (ba : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) (z : DiskInput ba) :=
  let ha : 1 < a := by linarith
  let F := physicalGravity ba hn e
  ContDiffAt ℝ ∞ F z ∧ DiskForceEq ha (diskResult ha (F z))
    (vectorValue ha (diskArgs ba z).1) (weightValue ba (diskArgs ba z).2)
    (radialPart e.val 1 0) (radialPart e.val 0 1)

theorem compatible_gravity_near (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) :
    ∃ W ∈ 𝓝 (referenceInput ba), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ hi : e ∈ Ioc (0:ℝ) (1/24), ∀ x ∈ W, CompatibleGravity ba bb h hn hm ⟨e,hi⟩ x := by
  refine local_compat (lowerInput ba bb h) (lowerInput ba bb h).continuous (lower_reference ba bb h)
    (PhysicalAt ba hn) (PhysicalAt bb hm) (CompatibleGravity ba bb h hn hm)
    (physical_near ba hn) (physical_near bb hm) ?_
  intro e x hx
  have ht := hx.self_of_nhds
  refine ⟨ht.1.1,ht.2.1,?_⟩
  refine hx.mono ?_
  intro y hy
  exact force_match ba bb h y (lowerInput ba bb h y)
    (physicalGravity ba hn e y) (physicalGravity bb hm e (lowerInput ba bb h y))
    _ _ rfl hy.1.2 hy.2.2
end Dust.Spectral
