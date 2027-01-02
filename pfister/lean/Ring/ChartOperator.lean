import Ring.WeakSymbol
import Ring.DriftBound
import Ring.Coordinates

noncomputable section
open MeasureTheory Dust.Finite
namespace Dust.Spectral
variable {u : XY → XY} {s : Set XY} {k : NNReal} {ε : ℝ}

def FluxActs (u : XY → XY) (M : Op) :=
  Acts M (fun p => (defectX u (xy p)).1) (fun p => (defectZ u (xy p)).1)
    (fun p => (defectX u (xy p)).2) (fun p => (defectZ u (xy p)).2)

def DriftActs (u : XY → XY) (ε : ℝ) (D : Op) :=
  ∀ x : Pair, (D x).1 =ᵐ[volume] (fun p => driftCoeff u ε (xy p) • x.1 p) ∧ (D x).2 = 0

theorem flux_exists (h : SmallChange u k) :
    ∃ M : Op, FluxActs u M ∧ ‖M‖ ≤ 2*(k:ℝ) := by
  have hx : Continuous (fun p => defectX u (xy p)) :=
    (continuous_const.sub h.cof_cont.1).comp xy.continuous
  have hz : Continuous (fun p => defectZ u (xy p)) :=
    (continuous_const.sub h.cof_cont.2).comp xy.continuous
  have hb (p : Plane) := h.defect_bound (xy p)
  obtain ⟨a,ha,ha'⟩ := scalar_exists hx.fst.measurable k.coe_nonneg
    (fun p => (norm_fst_le _).trans (hb p).1)
  obtain ⟨b,hb₁,hb'⟩ := scalar_exists hz.fst.measurable k.coe_nonneg
    (fun p => (norm_fst_le _).trans (hb p).2)
  obtain ⟨c,hc,hc'⟩ := scalar_exists hx.snd.measurable k.coe_nonneg
    (fun p => (norm_snd_le _).trans (hb p).1)
  obtain ⟨d,hd,hd'⟩ := scalar_exists hz.snd.measurable k.coe_nonneg
    (fun p => (norm_snd_le _).trans (hb p).2)
  exact ⟨_,matrix_acts ha hb₁ hc hd,matrix_bound k.coe_nonneg ha' hb' hc' hd'⟩

theorem drift_exists (h : LocalChart u k s) (he : 0 ≤ ε) (he' : ε ≤ 1/24) :
    ∃ D : Op, DriftActs u ε D ∧ ‖D‖ ≤ 10*ε := by
  obtain ⟨a,ha,ha'⟩ := scalar_exists ((h.drift_measurable ε).comp xy.continuous.measurable)
    (by positivity : 0 ≤ 10*ε) (fun p => h.drift_bound he he' (xy p))
  refine ⟨a.prodMap (0 : ScalarOp),fun x => ⟨ha x.1,rfl⟩,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(a x.1,(0:Coeff))‖ ≤ _
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact (a.le_opNorm x.1).trans (mul_le_mul ha' (norm_fst_le _) (norm_nonneg _) (by positivity))

def cost (k ε : ℝ) := ‖(lAction 0).op‖ * (2*k) + ‖low‖ * (10*ε)

theorem weak_chart (h : LocalChart u k s) (he : 0 ≤ ε) (he' : ε ≤ 1/24) :
    ∃ M D : Op, FluxActs u M ∧ DriftActs u ε D ∧ ‖weakOp M D‖ ≤ cost k ε := by
  obtain ⟨M,hm,hm'⟩ := flux_exists h.toSmallChange
  obtain ⟨D,hd,hd'⟩ := drift_exists h he he'
  exact ⟨M,D,hm,hd,(weak_bound M D).trans (add_le_add
    (mul_le_mul_of_nonneg_left hm' (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hd' (norm_nonneg _)))⟩

end Dust.Spectral
#print axioms Dust.Spectral.weak_chart
