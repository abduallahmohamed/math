import Ring.RevolveInverse
noncomputable section
open Dust.Finite Dust.Clock Real Set
namespace Dust.Spectral

def fixedBox := Icc (fun _ : Fin 3 => (-2:ℝ)) (fun _ => 2)

lemma fixedBox_compact : IsCompact fixedBox := isCompact_Icc

lemma section_box {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {x : Space}
    (hp : rad (sectionAt ε x) ≤ 3) : x ∈ fixedBox := by
  let p := sectionAt ε x
  have hs : p.1^2 + p.2^2 ≤ 3^2 := (sqrt_le_iff.mp hp).2
  have ha : p.1 ≤ 3 := by nlinarith [sq_nonneg p.2]
  have hb : -3 ≤ p.2 := by nlinarith [sq_nonneg p.1]
  have hc : p.2 ≤ 3 := by nlinarith [sq_nonneg p.1]
  have hr : cylR x ≤ 2 := by
    rw [← section_radius he.1]
    change 1 + ε * p.1 ≤ 2
    nlinarith [he.1,he.2]
  have hd : x 0 ^ 2 + x 1 ^ 2 ≤ 2^2 := (sqrt_le_iff.mp hr).2
  have hz : ε * p.2 = x 2 := mul_div_cancel₀ _ he.1.ne'
  have h2 : -2 ≤ x 2 ∧ x 2 ≤ 2 := by constructor <;> nlinarith [he.1,he.2]
  constructor <;> intro i <;> fin_cases i <;> simp only [Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),h2.1,h2.2]

lemma revolve_outside {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) (1/24)) {F : XY → XY}
    (ho : ∀ p, 3 < rad p → F p = p) {x : Space} (hx : x ∉ fixedBox) :
    revolve ε F x = x :=
  revolve_fixed he.1 (ho _ (lt_of_not_ge (fun h => hx (section_box he h))))
end Dust.Spectral
