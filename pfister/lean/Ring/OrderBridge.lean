import Ring.MotionGraph
import Ring.ShapeChart
import Ring.ForceUnique

noncomputable section
open Dust.Finite Dust.Clock
namespace Dust.Spectral
variable {a b c : ℝ}
set_option maxHeartbeats 380000

/-- Lower the plane order before restricting again. The minimum-norm extensions
at different orders need not agree outside the disk. -/
def lowerDisk (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) : DiskH ha →L[ℝ] DiskH hb :=
  (restrictH hb).comp ((ContinuousLinearMap.fst ℝ Coeff Coeff).comp
    ((inclusion h).comp ((ContinuousLinearMap.inl ℝ Coeff Coeff).comp (extendH ha))))

lemma lowerDisk_value (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (v : DiskH ha)
    {x : XY} (hx : x ∈ closedRegion 2) :
    diskValue hb (lowerDisk ha hb h v) x = diskValue ha v x := by
  let z : Pair := (extendH ha v,0)
  have hz : (inclusion h z).1 ∈ realPlane hb := by
    intro p
    rw [lower_embed hb ha h z p]
    exact v.val.property p
  change diskValue hb (restrictH hb (inclusion h z).1) x = _
  rw [restrict_value hb hz hx]
  have e := congrArg Complex.re (lower_embed hb ha h z (Finite.xy.symm x))
  exact e

theorem lowerDisk_injective (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) :
    Function.Injective (lowerDisk ha hb h) := by
  intro u v e
  apply diskValue_ext
  intro x hx
  rw [← lowerDisk_value ha hb h u hx,← lowerDisk_value ha hb h v hx,e]

theorem lowerDisk_trans (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (h : b ≤ a) (g : c ≤ b) (v : DiskH ha) :
    lowerDisk hb hc g (lowerDisk ha hb h v) = lowerDisk ha hc (g.trans h) v := by
  apply diskValue_ext
  intro x hx
  rw [lowerDisk_value _ _ _ _ hx,lowerDisk_value _ _ _ _ hx,lowerDisk_value _ _ _ _ hx]

def lowerVector (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) : DiskVector ha →L[ℝ] DiskVector hb :=
  (lowerDisk ha hb h).prodMap (lowerDisk ha hb h)

lemma lowerVector_value (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (V : DiskVector ha)
    {x : XY} (hx : x ∈ closedRegion 2) :
    vectorValue hb (lowerVector ha hb h V) x = vectorValue ha V x :=
  Prod.ext (lowerDisk_value ha hb h V.1 hx) (lowerDisk_value ha hb h V.2 hx)

lemma lowerVector_wave (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (V : DiskVector ha)
    (k : ℤ) : waveMap hb k (lowerVector ha hb h V) = lowerVector ha hb h (waveMap ha k V) := by
  apply vectorValue_ext
  intro x hx
  rw [lowerVector_value _ _ _ _ hx,waveMap_apply,waveMap_apply]
  have he := wave_read hb k (lowerVector ha hb h V) hx
  simp_rw [fun θ => lowerVector_value ha hb h V (diskTurn_inside θ hx)] at he
  have e := he.trans (wave_read ha k V hx).symm
  have h₁ := congrArg Complex.re e
  have h₂ := congrArg Complex.im e
  exact Prod.ext h₁ h₂

lemma lowerVector_mirror (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) {V : DiskVector ha}
    (hv : V ∈ mirrorDisk ha) : lowerVector ha hb h V ∈ mirrorDisk hb := by
  intro x hx
  have hy : (x.1,-x.2) ∈ closedRegion 2 := by simpa [closedRegion] using hx
  rw [lowerVector_value _ _ _ _ hy,lowerVector_value _ _ _ _ hx,hv x hx]

lemma lowerGraph_mem (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) (z : motionGraph ha) :
    (lowerVector ha hb h z.val.1,lowerVector ha hb h z.val.2) ∈ motionGraph hb := by
  have he (k : ℤ) : waveMap hb k (lowerVector ha hb h z.val.2) =
      (-((k:ℝ)^2)) • waveMap hb k (lowerVector ha hb h z.val.1) := by
    rw [lowerVector_wave,lowerVector_wave,z.property.2.2 k,map_smul]
  exact ⟨lowerVector_mirror ha hb h z.property.1,lowerVector_mirror ha hb h z.property.2.1,he⟩

def lowerGraph (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) : motionGraph ha →L[ℝ] motionGraph hb :=
  let L := lowerVector ha hb h
  ((L.prodMap L).comp (motionGraph ha).subtypeL).codRestrict (motionGraph hb)
    (lowerGraph_mem ha hb h)

theorem lowerGraph_injective (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) :
    Function.Injective (lowerGraph ha hb h) := by
  have hv : Function.Injective (lowerVector ha hb h) := by
    intro V W he
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    exact Prod.ext (lowerDisk_injective ha hb h e₁) (lowerDisk_injective ha hb h e₂)
  intro z w he
  have e := congrArg Subtype.val he
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  exact Subtype.ext (Prod.ext (hv e₁) (hv e₂))

end Dust.Spectral
