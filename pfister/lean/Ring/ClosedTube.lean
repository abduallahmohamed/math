import Ring.Target
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Filter Topology Set Real
namespace Dust

private lemma diskCompact : IsCompact {a : Disk | radiusSq a ≤ 1} := by
  have hc : Continuous radiusSq := by unfold radiusSq; fun_prop
  apply (isCompact_Icc (a := fun _ : Fin 2 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_le hc continuous_const)
  intro a ha
  change a 0 ^ 2 + a 1 ^ 2 ≤ 1 at ha
  constructor <;> intro i <;> fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]

private lemma pointContinuous (T : Tube) :
    Continuous (fun p : Disk × ℝ => T.point p.1 p.2) := by
  have hc := T.smooth.continuous
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Tube.point,cylinder] <;> fun_prop

theorem closedTube_of_interior {F : Fields} {T : Tube}
    (hi : ∀ x, 0 < F.rho x ↔ ∃ a θ, radiusSq a < 1 ∧ T.point a θ = x) :
    ∀ x, x ∈ F.support ↔ ∃ a θ, radiusSq a ≤ 1 ∧ T.point a θ = x := by
  let K := {a : Disk | radiusSq a ≤ 1} ×ˢ Icc (0:ℝ) (2*π)
  let f := fun p : Disk × ℝ => T.point p.1 p.2
  have hc : Continuous f := pointContinuous T
  have hK : IsCompact K := diskCompact.prod isCompact_Icc
  have hs : {x | 0 < F.rho x} ⊆ f '' K := by
    intro x hx
    obtain ⟨a,θ,ha,rfl⟩ := (hi x).mp hx
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < 2*π by positivity) θ 0
    rw [zero_add] at hn
    refine ⟨(a,θ-n • (2*π)),⟨ha.le,Ico_subset_Icc_self hn⟩,?_⟩
    simp [f,Tube.point,cylinder, zsmul_eq_mul]
  intro x
  constructor
  · intro hx
    obtain ⟨p,hp,he⟩ := closure_minimal hs (hK.image hc).isClosed hx
    exact ⟨p.1,p.2,hp.1,he⟩
  rintro ⟨a,θ,ha,rfl⟩
  have h : Continuous (fun t : ℝ => T.point (t • a) θ) :=
    hc.comp (f := fun t : ℝ => (t • a,θ)) (by fun_prop)
  have hlim : Tendsto (fun t : ℝ => T.point (t • a) θ) (𝓝[<] 1) (𝓝 (T.point a θ)) := by
    simpa using (h.continuousAt (x := 1)).continuousWithinAt (s := Iio 1) |>.tendsto
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds zero_lt_one)] with t ht ht'
  apply (hi _).mpr
  refine ⟨t • a, θ, ?_, rfl⟩
  have e : radiusSq (t • a) = t^2 * radiusSq a := by
    simp [radiusSq, mul_pow, mul_add]
  rw [e]
  change t < 1 at ht
  change 0 < t at ht'
  exact (mul_le_of_le_one_right (sq_nonneg _) ha).trans_lt (by nlinarith)

end Dust
#print axioms Dust.closedTube_of_interior
