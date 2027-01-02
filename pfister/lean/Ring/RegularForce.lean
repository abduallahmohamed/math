import Ring.Current

noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Dust.Finite

theorem force_regular {ε S L a b : ℝ}
    (he : 0 < ε) (hs : 0 < S) (hr : ∀ x z, (x,z) ∈ puncture L → 0 < S+ε*x) :
    Regular L (force ε S a b) (fun x z => diffForce ε S a b x z 0 1 0)
      (fun x z => diffForce ε S a b x z 0 0 1) := by
  have h : Continuous (fun p : ℝ × ℝ => (S,p)) := continuous_const.prodMk continuous_id
  have hc (u w : ℝ) : ContinuousOn
      (Function.uncurry (fun x z => diffForce ε S a b x z 0 u w)) (puncture L) := by
    intro p hp
    exact ((diff_continuousAt (a := a) (b := b) (v := 0) (u := u) (w := w)
      he hs (hr p.1 p.2 hp) hp.1).comp (x := p) h.continuousAt).continuousWithinAt
  refine ⟨?_, hc 1 0, hc 0 1, ?_⟩
  · intro p hp
    exact ((force_continuousAt (a := a) (b := b) he hs (hr p.1 p.2 hp) hp.1).comp
      (x := p) h.continuousAt).continuousWithinAt
  intro X Z U W hx hz cu cw r hp
  have d := (force_path_deriv (a := a) (b := b) (S := fun _ => S) (V := fun _ => 0)
    (y := r) (fun t => by simpa using hasDerivAt_const t S)
    hx hz continuous_const cu cw hs (hr _ _ hp) he hp.1).2
  change HasDerivAt _ (diffForce ε S a b (X r) (Z r) 0 (U r) (W r)) r at d
  rw [pair_linear hs (hr _ _ hp) he hp.1, zero_mul, zero_add] at d
  simpa only [mul_comm] using d

theorem Regular.mul {L : ℝ} {F Fx Fz G Gx Gz : Scalar}
    (hf : Regular L F Fx Fz) (hg : Regular L G Gx Gz) :
    Regular L (fun x z => F x z * G x z)
      (fun x z => Fx x z * G x z + F x z * Gx x z)
      (fun x z => Fz x z * G x z + F x z * Gz x z) := by
  refine ⟨hf.cont.mul hg.cont, (hf.dx.mul hg.cont).add (hf.cont.mul hg.dx),
    (hf.dz.mul hg.cont).add (hf.cont.mul hg.dz), ?_⟩
  intro X Z U W hx hz cu cw r hp
  have d := (hf.path X Z U W hx hz cu cw r hp).mul (hg.path X Z U W hx hz cu cw r hp)
  convert d using 1
  ring

end Dust.Finite
#print axioms Dust.Finite.force_regular
#print axioms Dust.Finite.Regular.mul
