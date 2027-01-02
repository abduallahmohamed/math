import Ring.CompactSelection

noncomputable section
open MeasureTheory Set Real
namespace Dust.Finite
open Dust.Force

/-- Extend the pair response linearly to all labels, including the null diagonal. -/
def linearResponse (ε a b : ℝ) (X : Plane → Plane) (w : Plane → ℝ)
    (V : Plane → Plane) (g : Plane → ℝ) (p q : Plane) : ℝ :=
  let d := diffForce ε (1+ε*X q 0) a b ((X p-X q) 0) ((X p-X q) 1)
  w q * (V q 0 * d 1 0 0 + (V p - V q) 0 * d 0 1 0 + (V p - V q) 1 * d 0 0 1) +
    kernel ε a b X g p q

variable {ε a b c : ℝ} {X V U : Plane → Plane} {w g k : Plane → ℝ} {p q : Plane}

lemma linearResponse_add :
    linearResponse ε a b X w (V+U) (g+k) p q =
    linearResponse ε a b X w V g p q + linearResponse ε a b X w U k p q := by
  simp only [linearResponse, kernel, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply]
  ring

lemma linearResponse_smul :
    linearResponse ε a b X w (c • V) (c • g) p q =
    c * linearResponse ε a b X w V g p q := by
  simp only [linearResponse, kernel, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma linearResponse_eq (he : 0<ε) (hs : 0<1+ε*X q 0) (hr : 0<1+ε*X p 0)
    (hd : 0<‖X p-X q‖) :
    linearResponse ε a b X w V g p q =
      dkernel ε a b X V w p q + kernel ε a b X g p q := by
  have hR : 0 < 1+ε*X q 0 + ε*(X p-X q) 0 := by
    rw [PiLp.sub_apply]
    linarith
  have hd' : 0 < (X p-X q) 0 ^ 2 + (X p-X q) 1 ^ 2 := (coords _) ▸ sq_pos_of_pos hd
  rw [dkernel, pair_linear hs hR he hd']
  rfl

lemma linearResponse_meas (hx : Measurable X) (hw : Measurable w)
    (hv : Measurable V) (hg : Measurable g) :
    StronglyMeasurable (Function.uncurry (linearResponse ε a b X w V g)) := by
  have h (i : Fin 2) : Measurable (fun p => X p i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp hx
  have k' (i : Fin 2) : Measurable (fun p => V p i) :=
    (PiLp.continuous_apply 2 _ i).measurable.comp hv
  have d (v u z : ℝ) : StronglyMeasurable (fun p : Plane × Plane =>
      diffForce ε (1+ε*X p.2 0) a b ((X p.1-X p.2) 0) ((X p.1-X p.2) 1) v u z) := by
    let K := fun p : Plane × Plane => variation ε (1+ε*X p.2 0) a b
      ((X p.1-X p.2) 0) ((X p.1-X p.2) 1) v u z
    have hm : Measurable (Function.uncurry K) := by
      change Measurable (fun p : (Plane × Plane) × ℝ => K p.1 p.2)
      simp only [K, PiLp.sub_apply, variation, component, halfSep, sep, chord]
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) 1))
  have dv (i : Fin 2) : StronglyMeasurable
      (fun p : Plane × Plane => (V p.1 - V p.2) i) :=
    (((k' i).comp measurable_fst).sub ((k' i).comp measurable_snd)).stronglyMeasurable
  exact ((hw.comp measurable_snd).stronglyMeasurable.mul
    (((((k' 0).comp measurable_snd).stronglyMeasurable.mul (d 1 0 0)).add
      ((dv 0).mul (d 0 1 0))).add ((dv 1).mul (d 0 0 1)))).add (measurable_kernel hx hg)

end Dust.Finite
#print axioms Dust.Finite.linearResponse_eq
#print axioms Dust.Finite.linearResponse_meas
