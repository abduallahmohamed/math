import Ring.RealPlane
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
noncomputable section
open Dust.Finite Set
open scoped InnerProductSpace
namespace Dust.Spectral
variable {r : ℝ}
set_option maxHeartbeats 1000000

instance realPlaneComplete (h : 1 < r) : CompleteSpace (realPlane h) :=
  @IsClosed.completeSpace_coe _ _ _ _ (realPlane_closed h)

def vanish (h : 1 < r) (s : Set XY) : Submodule ℝ (realPlane h) where
  carrier := {x | ∀ p ∈ s, realAt h (xy.symm p) x.val = 0}
  zero_mem' := by intro p _; simp
  add_mem' := by intro x y hx hy p hp; simp [hx p hp,hy p hp]
  smul_mem' := by intro c x hx p hp; simp [hx p hp]

theorem vanish_closed (h : 1 < r) (s : Set XY) :
    IsClosed (vanish h s : Set (realPlane h)) := by
  change IsClosed {x : realPlane h | ∀ p ∈ s, realAt h (xy.symm p) x.val = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq
    ((realAt h (xy.symm p)).continuous.comp continuous_subtypeVal) continuous_const

instance vanishComplete (h : 1 < r) (s : Set XY) : CompleteSpace (vanish h s) :=
  @IsClosed.completeSpace_coe _ _ _ _ (vanish_closed h s)

/-- Real restriction space on the closed label disk, in minimum-norm coordinates. -/
abbrev DiskH (h : 1 < r) := ↥((vanish h (closedRegion 2))ᗮ)
abbrev WeightH (h : 1 < r) := ↥(vanish h (closedRegion (3/2))ᶜ)

def extendH (h : 1 < r) : DiskH h →L[ℝ] Coeff :=
  (realPlane h).subtypeL.comp ((vanish h (closedRegion 2))ᗮ).subtypeL

def restrictH (h : 1 < r) : Coeff →L[ℝ] DiskH h :=
  ((vanish h (closedRegion 2))ᗮ).orthogonalProjectionOnto.comp
    (realPlane h).orthogonalProjectionOnto

lemma extendH_norm (h : 1 < r) (x : DiskH h) : ‖extendH h x‖ = ‖x‖ := rfl

lemma restrictH_bound (h : 1 < r) (x : Coeff) : ‖restrictH h x‖ ≤ ‖x‖ :=
  (((vanish h (closedRegion 2))ᗮ).norm_orthogonalProjectionOnto_apply_le _).trans
    ((realPlane h).norm_orthogonalProjectionOnto_apply_le x)

lemma restrict_extend (h : 1 < r) (x : DiskH h) : restrictH h (extendH h x) = x := by
  change ((vanish h (closedRegion 2))ᗮ).orthogonalProjectionOnto
    ((realPlane h).orthogonalProjectionOnto x.val.val) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

def diskValue (h : 1 < r) (x : DiskH h) (p : XY) := realAt h (xy.symm p) (extendH h x)

lemma restrict_value (h : 1 < r) {x : Coeff} (hx : x ∈ realPlane h)
    {p : XY} (hp : p ∈ closedRegion 2) :
    diskValue h (restrictH h x) p = realAt h (xy.symm p) x := by
  let y : realPlane h := ⟨x,hx⟩
  let M := vanish h (closedRegion 2)
  have hz : y - Mᗮ.starProjection y ∈ M := by
    have hh := Submodule.sub_starProjection_mem_orthogonal (K := Mᗮ) y
    rw [M.orthogonal_orthogonal] at hh
    exact hh
  have he : realAt h (xy.symm p) (y - Mᗮ.starProjection y).val = 0 := hz _ hp
  rw [Submodule.coe_sub,map_sub,sub_eq_zero] at he
  change realAt h (xy.symm p) (Mᗮ.orthogonalProjectionOnto
    ((realPlane h).orthogonalProjectionOnto y.val)).val.val = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact he.symm

theorem restrict_iff (h : 1 < r) (x y : realPlane h) :
    restrictH h x.val = restrictH h y.val ↔
      ∀ p ∈ closedRegion 2, realAt h (xy.symm p) x.val = realAt h (xy.symm p) y.val := by
  constructor
  · intro he p hp
    rw [← restrict_value h x.property hp,← restrict_value h y.property hp,he]
  intro he
  have hz : x - y ∈ vanish h (closedRegion 2) := by
    intro p hp
    rw [Submodule.coe_sub,map_sub,he p hp,sub_self]
  rw [← sub_eq_zero,← map_sub]
  change ((vanish h (closedRegion 2))ᗮ).orthogonalProjectionOnto
    ((realPlane h).orthogonalProjectionOnto (x-y).val) = 0
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_eq_zero_iff,Submodule.orthogonal_orthogonal]
  exact hz

theorem extend_minimal (h : 1 < r) (x : DiskH h) (y : realPlane h)
    (hy : ∀ p ∈ closedRegion 2, diskValue h x p = realAt h (xy.symm p) y.val) :
    ‖extendH h x‖ ≤ ‖y.val‖ := by
  have he := (restrict_iff h x.val y).mpr hy
  change restrictH h (extendH h x) = _ at he
  rw [restrict_extend] at he
  rw [extendH_norm,he]
  exact restrictH_bound h _
end Dust.Spectral
