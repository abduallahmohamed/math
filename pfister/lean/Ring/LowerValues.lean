import Ring.ShiftCompat
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096


def lowerMotion (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) :=
  (lowerGraph ha hb h).prodMap (ContinuousLinearMap.id ℝ ℝ)

def lowerOutput (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) :
    (DiskOutput ha × ℝ) →L[ℝ] (DiskOutput hb × ℝ) :=
  (lowerVector ha hb h).prodMap (ContinuousLinearMap.id ℝ ℝ)

lemma lowerMotion_eq (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (z : motionGraph ha × ℝ) :
    lowerMotion ha hb h z = lowerState ha hb h z := rfl

lemma lower_values (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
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
      lowerOutput ha hb h (thinResidual ba hn ⟨e,hi⟩ z) = thinResidual bb hm ⟨e,hi⟩ (L z) := by
  intro ha hb L z hga' hgb' va vb
  unfold L at hgb'
  rw [lower_position] at hgb'
  have hg := lower_force ha hb h (d := positionPart ha z)
    (x := diskResult ha (movingGravity ba hn ⟨e,hi⟩ z))
    (y := diskResult hb (movingGravity bb hm ⟨e,hi⟩ (L z)))
    hga' hgb'
  have hs := lower_spin ha hb h e z va vb
  apply Prod.ext
  · change lowerVector ha hb h (clockTimes ha z.1.val.2 -
        diskResult ha (restrictedFlat ba hn (referenceCap ba) (referenceInput ba)) -
        cubicSpin ha (e,z) + diskResult ha (movingGravity ba hn ⟨e,hi⟩ z)) =
      clockTimes hb (L z).1.val.2 -
        diskResult hb (restrictedFlat bb hm (referenceCap bb) (referenceInput bb)) -
        cubicSpin hb (e,L z) + diskResult hb (movingGravity bb hm ⟨e,hi⟩ (L z))
    rw [map_add,map_sub,map_sub,lower_clock,lower_ref ba bb h hn hm,hg,hs]
    rfl
  · change centerShift ha (positionPart ha z) + 0 = centerShift hb (positionPart hb (L z)) + 0
    unfold L
    rw [lower_position,lower_center]

theorem lower_values_near (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (hm : b ≤ 2*m) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    NearThin (fun e z => lowerOutput ha hb h (thinResidual ba hn e z) =
      thinResidual bb hm e (lowerState ha hb h z)) := by
  intro ha hb
  exact near_pair _ (lower_tendsto ha hb h)
    (near_terms ba hn) (near_terms bb hm) fun e z p q =>
      lower_values ba bb h hn hm e.val e.property z p.1 q.1 p.2 q.2
end Dust.Spectral
