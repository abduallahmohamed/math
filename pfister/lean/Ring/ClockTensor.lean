import Ring.RelMotion
import Ring.Target

noncomputable section
namespace Dust.RelMotion
open Dust.Finite
set_option maxHeartbeats 900000

def perturbed (δ : ℝ) (H : Tensor) : Tensor := fun i j => flat i j + δ^2 * H i j
def meridian (δ : ℝ) (V : XY) := velocity δ 0 0 V
def phiVec (R : ℝ) : Vec := ![0,0,R,0]
def coeffA (δ : ℝ) (V : XY) (H : Tensor) :=
  pairing (perturbed δ H) (meridian δ V) (meridian δ V)
def coeffC (δ R : ℝ) (H : Tensor) := pairing (perturbed δ H) (phiVec R) (phiVec R)
def coeffD (δ R : ℝ) (V : XY) (H : Tensor) :=
  δ * pairing H (meridian δ V) (phiVec R)

theorem flat_eq (i j : Index) : flat i j = Dust.flat i j := by
  fin_cases i <;> fin_cases j <;> simp [flat,Dust.flat]

theorem phiVec_axial (R Z : ℝ) : phiVec R = axial ![R,0,Z] := by
  simp [phiVec,axial]

@[simp] theorem coeffA_zero (V : XY) (H : Tensor) : coeffA 0 V H = -1 := by
  simp [coeffA,pairing,perturbed,flat_eq,Dust.flat,meridian,velocity,Index,Fin.sum_univ_succ]

@[simp] theorem coeffC_zero (R : ℝ) (H : Tensor) : coeffC 0 R H = R^2 := by
  simp [coeffC,pairing,perturbed,flat_eq,Dust.flat,phiVec,Index,Fin.sum_univ_succ,sq]

@[simp] theorem coeffD_zero (R : ℝ) (V : XY) (H : Tensor) : coeffD 0 R V H = 0 := by
  simp [coeffD]

lemma velocity_split (δ R b : ℝ) (V : XY) :
    velocity δ R b V = meridian δ V + (δ*b) • phiVec R := by
  funext i
  fin_cases i <;> simp [velocity,meridian,phiVec]
  ring

private lemma pair_left (g : Tensor) (u v w : Vec) (a b : ℝ) :
    pairing g (a • (u + b • v)) w = a * (pairing g u w + b * pairing g v w) := by
  simp only [pairing,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma pair_symm (δ : ℝ) {H : Tensor} (hs : ∀ i j, H i j = H j i) (u v : Vec) :
    pairing (perturbed δ H) u v = pairing (perturbed δ H) v u := by
  unfold pairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : flat j i = flat i j := by
    rw [flat_eq,flat_eq]
    by_cases h : i = j
    · rw [h]
    simp [Dust.flat,h,Ne.symm h]
  rw [perturbed,perturbed,he,hs j i]
  ring

lemma pair_meridian_phi (δ R : ℝ) (V : XY) (H : Tensor) :
    pairing (perturbed δ H) (meridian δ V) (phiVec R) = δ * coeffD δ R V H := by
  simp [coeffD,pairing,perturbed,flat_eq,Dust.flat,meridian,velocity,phiVec,Index,
    Fin.sum_univ_succ]
  ring

theorem clock_axial (δ R b γ : ℝ) (V : XY) (H : Tensor) :
    pairing (perturbed δ H) (γ • velocity δ R b V) (phiVec R) =
      δ * (γ * (coeffD δ R V H + b * coeffC δ R H)) := by
  rw [velocity_split,pair_left,pair_meridian_phi,coeffC]
  ring

theorem clock_norm (δ R b γ : ℝ) (V : XY) (H : Tensor) (hs : ∀ i j, H i j = H j i) :
    pairing (perturbed δ H) (γ • velocity δ R b V) (γ • velocity δ R b V) =
      γ^2 * (coeffA δ V H + 2*δ^2*b*coeffD δ R V H + δ^2*b^2*coeffC δ R H) := by
  rw [velocity_split,pair_left,pair_symm δ hs (meridian δ V),pair_symm δ hs (phiVec R),
    pair_left,pair_left,pair_symm δ hs (phiVec R) (meridian δ V),pair_meridian_phi,
    coeffA,coeffC]
  ring

end Dust.RelMotion
