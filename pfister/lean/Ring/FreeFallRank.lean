import Ring.ChartStar
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

lemma pair_sub_right (g : Tensor) (v w u : Vec) (c : ℝ) :
    pairing g v (w - c • u) = pairing g v w - c * pairing g v u := by
  simp only [pairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma pair_sub_left (g : Tensor) (v u w : Vec) (c : ℝ) :
    pairing g (v - c • u) w = pairing g v w - c * pairing g u w := by
  simp only [pairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sub_mul,
    Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem free_fall_rank {g : Tensor} {A u : Vec} {R Z : ℝ} (hr : 0 < R)
    (hs : ∀ i j, g i j = g j i)
    (hp : ∀ v : Vec, v 0 = 0 → v ≠ 0 → 0 < pairing g v v)
    (hu : pairing g u u = -1) (ht : 0 < u 0)
    (ho : pairing g A u = 0) (ha : pairing g A (axial ![R,0,Z]) = 0)
    (hx : A 1 * u 0 = u 1 * A 0) (hz : A 3 * u 0 = u 3 * A 0) : A = 0 := by
  let c := A 0 / u 0
  let B := A - c • u
  have h0 : B 0 = 0 := by simp [B,c,ht.ne']
  have h1 : B 1 = 0 := by
    change A 1 - A 0 / u 0 * u 1 = 0
    field_simp
    nlinarith
  have h3 : B 3 = 0 := by
    change A 3 - A 0 / u 0 * u 3 = 0
    field_simp
    nlinarith
  have hb : B = (B 2 / R) • axial ![R,0,Z] := by
    ext i
    fin_cases i <;> simp [axial,h0,h1,h3,hr.ne']
  have he : pairing g A B = 0 := by
    rw [hb,show pairing g A ((B 2 / R) • axial ![R,0,Z]) =
      B 2 / R * pairing g A (axial ![R,0,Z]) by
        simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,ha,mul_zero]
  have huA : pairing g u A = 0 := by
    rw [← ho]
    unfold pairing
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring
  have hn : pairing g B B = -(c^2) := by
    change pairing g (A - c • u) B = _
    rw [pair_sub_left,he,show pairing g u B = c by
      rw [show B = A - c • u from rfl,pair_sub_right,huA,hu]; ring]
    ring
  have hB : B = 0 := by
    by_contra h
    nlinarith [hp B h0 h,sq_nonneg c]
  have hc : c = 0 := by
    rw [hB] at hn
    simp [pairing] at hn
    exact hn
  simpa [B,hc] using hB
end Dust.Spectral
