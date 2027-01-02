import Ring.ThinBranch
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

def ringField (e : ℝ) (u : XY → XY) (x : XY) : XY :=
  (signedField u (closedRegion (3/2)) density (radialPart e 1 0) (deform u x),
   signedField u (closedRegion (3/2)) density (radialPart e 0 1) (deform u x))

lemma ringField_ae {h : 1 < a} {V : DiskVector h} {u : XY → XY} {e : ℝ}
    (hf : DiskForceEq h V u density (radialPart e 1 0) (radialPart e 0 1)) :
    ∀ᵐ x ∂volume, x ∈ closedRegion 2 → vectorValue h V x = ringField e u x := by
  have hi : MeasurePreserving Finite.xy.symm volume volume :=
    MeasurePreserving.symm Finite.xy.toHomeomorph.toMeasurableEquiv xy_volume
  filter_upwards [hi.quasiMeasurePreserving.ae hf] with x hx
  simpa only [Finite.xy.apply_symm_apply,ringField] using hx

lemma thin_center (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) :
    let h : 1 < a := by linarith
    ∀ z, thinResidual b hn e z = 0 →
      (∫ x in {x : XY | x.1^2+x.2^2 < 4},
        density x * (deform (vectorValue h (positionPart h z)) x).1) = 0 := by
  intro h z hz
  have he : centerShift h (positionPart h z) + 0 = 0 := congrArg Prod.snd hz
  simp only [deform,Prod.fst_add,mul_add]
  rw [integral_add center_integrable.integrableOn (center_integrand h _).integrableOn,
    center_disk,zero_add]
  exact (add_zero _).symm.trans he

lemma value_balance (h : 1 < a) (A R S G : DiskVector h) (x : XY)
    (hz : A - R - S + G = 0) :
    vectorValue h A x - vectorValue h R x + vectorValue h G x = vectorValue h S x := by
  have he : A - R + G = S := by
    rw [← sub_eq_zero,add_sub_right_comm]
    exact hz
  rw [← he]
  simp [vectorValue,diskValue]

theorem thin_balance (b : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    ∃ t ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, thinResidual b hn ⟨e,he⟩ z = 0 →
      let u := vectorValue h (positionPart h z)
      ∀ᵐ x ∂volume, x ∈ closedRegion 2 →
        speedSq x • (vectorValue h z.1.val.2 x - x) + ringField e u x =
          (z.2 / (1+e*(deform u x).1)^3,0) := by
  intro h
  obtain ⟨s,hs,hg⟩ := gravity_near b hn
  obtain ⟨t,ht,hv⟩ := spin_small h
  refine ⟨s ∩ t,inter_mem hs ht,?_⟩
  filter_upwards [hg,hv] with e he hv'
  intro hi z hz hz' u
  have hf := (he hi z hz.1).2.2
  filter_upwards [ringField_ae hf] with x hx
  intro hd
  have hh := congrArg Prod.fst hz'
  have hb := value_balance h (clockTimes h z.1.val.2)
    (diskResult h (restrictedFlat b hn (referenceCap b) (referenceInput b)))
    (cubicSpin h (e,z)) (diskResult h (movingGravity b hn ⟨e,hi⟩ z)) x hh
  rw [clockTimes_apply h _ hd,reference_force b hn x hd,hx hd,
      cubicSpin_apply h _ (hv' z hz.2) x hd,← smul_sub] at hb
  exact hb

end Dust.Spectral
