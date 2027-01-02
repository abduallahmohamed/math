import Ring.NewtonBranch
import Ring.OrderForce
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096

def lowerState (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (z : motionGraph ha × ℝ) : motionGraph hb × ℝ :=
  (⟨(lowerVector ha hb h z.1.val.1,lowerVector ha hb h z.1.val.2),
    lowerGraph_mem ha hb h z.1⟩,z.2)

lemma lower_tendsto (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) :
    Tendsto (lowerState ha hb h) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (lowerState ha hb h) := by
    apply Continuous.prodMk _ continuous_snd
    apply Continuous.subtype_mk
    have ht : Continuous (fun z : motionGraph ha × ℝ => z.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((lowerVector ha hb h).continuous.comp ht.fst).prodMk
      ((lowerVector ha hb h).continuous.comp ht.snd)
  have hz : lowerState ha hb h 0 = 0 := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    exact Prod.ext (map_zero (lowerVector ha hb h)) (map_zero (lowerVector ha hb h))
  simpa only [hz] using hc.tendsto 0

lemma lower_position (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (z : motionGraph ha × ℝ) :
    positionPart hb (lowerState ha hb h z) = lowerVector ha hb h (positionPart ha z) := rfl

lemma lower_accel (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (z : motionGraph ha × ℝ) :
    (lowerState ha hb h z).1.val.2 = lowerVector ha hb h z.1.val.2 := rfl

lemma lower_t (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (z : motionGraph ha × ℝ) :
    (lowerState ha hb h z).2 = z.2 := by unfold lowerState; rfl

lemma lower_spin (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (e : ℝ) (z : motionGraph ha × ℝ)
    (hv : ‖diskMul ha (radiusShift ha (e,z))‖ < 1)
    (hw : ‖diskMul hb (radiusShift hb (e,lowerState ha hb h z))‖ < 1) :
    lowerVector ha hb h (cubicSpin ha (e,z)) =
      cubicSpin hb (e,lowerState ha hb h z) := by
  apply vectorValue_ext
  intro x hx
  have he : vectorValue hb (positionPart hb (lowerState ha hb h z)) x =
      vectorValue ha (positionPart ha z) x := by
    rw [lower_position,lowerVector_value _ _ _ _ hx]
  rw [lowerVector_value _ _ _ _ hx,cubicSpin_apply ha _ hv x hx,cubicSpin_apply hb _ hw x hx]
  simp only [deform,he,lower_t]

lemma lower_ref (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    lowerVector ha hb h (diskResult ha (restrictedFlat ba hn (referenceCap ba) (referenceInput ba))) =
      diskResult hb (restrictedFlat bb hm (referenceCap bb) (referenceInput bb)) := by
  intro ha hb
  apply vectorValue_ext
  intro x hx
  rw [lowerVector_value _ _ _ _ hx,reference_force ba hn x hx,reference_force bb hm x hx]

lemma thin_zero_iff (ba : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) :
    let ha : 1 < a := by linarith
    ∀ z, thinResidual ba hn e z = 0 ↔
      (clockTimes ha z.1.val.2 -
        diskResult ha (restrictedFlat ba hn (referenceCap ba) (referenceInput ba)) -
        cubicSpin ha (e.val,z) + diskResult ha (movingGravity ba hn e z) = 0 ∧
      centerShift ha (positionPart ha z) + 0 = 0) := by
  intro ha z
  exact Prod.ext_iff

lemma lower_zero (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) (e : ℝ) (hi : e ∈ Ioc (0:ℝ) (1/24)) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    let L := lowerState ha hb h
    ∀ z, DiskForceEq ha (diskResult ha (movingGravity ba hn ⟨e,hi⟩ z))
        (vectorValue ha (positionPart ha z)) density (radialPart e 1 0) (radialPart e 0 1) →
      DiskForceEq hb (diskResult hb (movingGravity bb hm ⟨e,hi⟩ (L z)))
        (vectorValue hb (positionPart hb (L z))) density (radialPart e 1 0) (radialPart e 0 1) →
      ‖diskMul ha (radiusShift ha (e,z))‖ < 1 →
      ‖diskMul hb (radiusShift hb (e,L z))‖ < 1 →
      thinResidual ba hn ⟨e,hi⟩ z = 0 → thinResidual bb hm ⟨e,hi⟩ (L z) = 0 := by
  intro ha hb L z hga' hgb' va vb hz'
  unfold L at hgb'
  rw [lower_position] at hgb'
  have hg := lower_force ha hb h (d := positionPart ha z)
    (x := diskResult ha (movingGravity ba hn ⟨e,hi⟩ z))
    (y := diskResult hb (movingGravity bb hm ⟨e,hi⟩ (L z)))
    hga' hgb'
  have hs := lower_spin ha hb h e z va vb
  obtain ⟨he,hc⟩ := (thin_zero_iff ba hn _ z).mp hz'
  apply (thin_zero_iff bb hm _ _).mpr
  constructor
  · have ht := congrArg (lowerVector ha hb h) he
    rw [map_add,map_sub,map_sub,lower_clock,lower_ref ba bb h hn hm,hs,hg,map_zero] at ht
    rw [lower_accel]
    exact ht
  · rw [lower_position,lower_center]
    exact hc

def NearThin {E : Type} [TopologicalSpace E] [Zero E] (P : ThinIndex → E → Prop) :=
  ∃ t ∈ 𝓝 (0:E), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
    ∀ z ∈ t, P ⟨e,he⟩ z

lemma near_pair {E F : Type} [TopologicalSpace E] [Zero E] [TopologicalSpace F] [Zero F]
    {P : ThinIndex → E → Prop} {Q : ThinIndex → F → Prop} (R : ThinIndex → E → Prop)
    {L : E → F} (hl : Tendsto L (𝓝 0) (𝓝 0)) (hp : NearThin P) (hq : NearThin Q)
    (hi : ∀ e z, P e z → Q e (L z) → R e z) : NearThin R := by
  obtain ⟨s,hs,h₁⟩ := hp
  obtain ⟨t,ht,h₂⟩ := hq
  refine ⟨s ∩ L ⁻¹' t,inter_mem hs (hl ht),?_⟩
  filter_upwards [h₁,h₂] with e he hf
  exact fun h z hz => hi _ _ (he h z hz.1) (hf h (L z) hz.2)

lemma near_terms (ba : 1 < a-1) (hn : a ≤ 2*n) :
    let ha : 1 < a := by linarith
    NearThin (fun e z => DiskForceEq ha (diskResult ha (movingGravity ba hn e z))
        (vectorValue ha (positionPart ha z)) density (radialPart e.val 1 0) (radialPart e.val 0 1) ∧
      ‖diskMul ha (radiusShift ha (e.val,z))‖ < 1) := by
  intro ha
  obtain ⟨s,hs,hg⟩ := gravity_near ba hn
  obtain ⟨t,ht,hv⟩ := spin_small ha
  refine ⟨s ∩ t,inter_mem hs ht,?_⟩
  filter_upwards [hg,hv] with e he hf
  exact fun hi z hz => ⟨(he hi z hz.1).2.2,hf z hz.2⟩

theorem lower_residual (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∃ t ∈ 𝓝 (0 : motionGraph ha × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, thinResidual ba hn ⟨e,he⟩ z = 0 →
        thinResidual bb hm ⟨e,he⟩ (lowerState ha hb h z) = 0 := by
  intro ha hb
  exact near_pair (fun e z => thinResidual ba hn e z = 0 →
      thinResidual bb hm e (lowerState ha hb h z) = 0) (lower_tendsto ha hb h)
    (near_terms ba hn) (near_terms bb hm) fun e z p q =>
      lower_zero ba bb h hn hm e.val e.property z p.1 q.1 p.2 q.2

end Dust.Spectral
