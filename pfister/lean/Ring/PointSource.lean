import Ring.Current
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Dust.Finite

structure Source (L C k : ℝ) (F G : Scalar) : Prop where
  regular : ∃ Fx Fz Gx Gz : Scalar, Regular L F Fx Fz ∧ Regular L G Gx Gz ∧
    ∀ x z, (x,z) ∈ puncture L → Fx x z + Gz x z = 0
  bounded : ∀ r ∈ Ioc 0 L, ∀ t : ℝ, ‖r * polarVal F r t‖ ≤ C ∧ ‖r * polarVal G r t‖ ≤ C
  limit : ∀ t : ℝ, Tendsto (fun r => flux F G r t) (𝓝[>] 0) (𝓝 k)

structure Probe (L M : ℝ) (φ u v : Scalar) : Prop where
  regular : Regular L φ u v
  center : ContinuousAt (Function.uncurry φ) (0,0)
  bounded : ∀ r ∈ Ioc 0 L, ∀ t : ℝ, ‖polarVal φ r t‖ ≤ M ∧
    ‖polarVal u r t‖ ≤ M ∧ ‖polarVal v r t‖ ≤ M
  outer : ∀ t : ℝ, polarVal φ L t = 0

def pairing (F G u v : Scalar) : Scalar := fun x z => F x z * u x z + G x z * v x z

variable {L C M k : ℝ} {F G φ u v : Scalar}

lemma polar_cont {f : Scalar} (hf : ContinuousOn (Function.uncurry f) (puncture L)) :
    ContinuousOn (Function.uncurry (polarVal f)) (Ioc 0 L ×ˢ Icc 0 (2*π)) :=
  hf.comp (f := fun p : ℝ × ℝ => (p.1*cos p.2,p.1*sin p.2))
    (by fun_prop) fun _ h => polar_mem h.1.1 h.1.2 _

lemma pairing_cont (h : Source L C k F G) (g : Probe L M φ u v) :
    ContinuousOn (Function.uncurry (pairing F G u v)) (puncture L) := by
  obtain ⟨_,_,_,_,hf,hg,_⟩ := h.regular
  exact (hf.cont.mul g.regular.dx).add (hg.cont.mul g.regular.dz)
