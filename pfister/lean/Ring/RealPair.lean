import Ring.ProbeBridge
import Ring.ChartGain
import Ring.FluxEquation

noncomputable section
open MeasureTheory Dust.Finite
open scoped SchwartzMap LineDeriv
namespace Dust.Spectral

variable {x : Pair} {f g : XY → ℝ}

def RealPair (x : Pair) (f g : XY → ℝ) := IsRealRep x.1 f ∧ IsRealRep x.2 g

lemma RealPair.rotate_pair (h : RealPair x f g) : RealPair (rotate x) g (-f) := by
  refine ⟨h.2, (Lp.coeFn_neg x.1).trans ?_⟩
  filter_upwards [h.1] with p hp
  simp [hp]

lemma probe_integrable {a : Coeff} (ha : IsRealRep a f)
    (l : ℂ →L[ℝ] ℝ) (φ : Probe) (v : Plane) :
    Integrable (fun q => f q * fderiv ℝ (probe l φ) q (xy v)) := by
  rw [← xy_volume.integrable_comp_emb xy.toHomeomorph.measurableEmbedding]
  have hi := ((∂_{v} φ).memLp 2 (by norm_num) volume).integrable_mul (Lp.memLp a)
  apply (l.integrable_comp hi).congr
  filter_upwards [ha] with p hp
  simp only [Function.comp_apply,Pi.mul_apply,hp,probe_deriv]
  rw [mul_comm,← Complex.real_smul,map_smul]
  rfl

lemma xy_axes : xy (axes 0) = (1,0) ∧ xy (axes 1) = (0,1) := by
  simp [xy_apply,axes,EuclideanSpace.basisFun_apply]

theorem div_test (h : RealPair x f g) (l : ℂ →L[ℝ] ℝ) (φ : Probe) :
    l ((Lmap (realize 0 x)).1 φ) = -(∫ q, gradientPair f g (probe l φ) q) := by
  change l (((∂_{axes 0} (represent 0 x.1)) φ) + ((∂_{axes 1} (represent 0 x.2)) φ)) = _
  have hi := probe_integrable h.1 l φ (axes 0)
  have hj := probe_integrable h.2 l φ (axes 1)
  rw [xy_axes.1] at hi
  rw [xy_axes.2] at hj
  rw [map_add,probe_partial h.1,probe_partial h.2,xy_axes.1,xy_axes.2,
    ← neg_add,← integral_add hi hj]
  rfl

theorem curl_rotate (x : Pair) :
    (Lmap (realize 0 x)).2 = (Lmap (realize 0 (rotate x))).1 := by
  change dx (represent 0 x.2) - dy (represent 0 x.1) =
    dx (represent 0 x.2) + dy (represent 0 (-x.1))
  simp [dy,sub_eq_add_neg]


variable {M D : Op} {u : XY → XY} {F G : XY → ℝ} {ε : ℝ}

def fx (u : XY → XY) (f g : XY → ℝ) (p : XY) :=
  (defectX u p).1 * f p + (defectZ u p).1 * g p
def fz (u : XY → XY) (f g : XY → ℝ) (p : XY) :=
  (defectX u p).2 * f p + (defectZ u p).2 * g p

lemma flux_rep (hm : FluxActs u M) (h : RealPair x f g) : RealPair (M x) (fx u f g) (fz u f g) := by
  constructor
  · filter_upwards [(hm x).1,h.1,h.2] with p hp ha hb
    simp [hp,ha,hb,fx,Complex.real_smul]
  · filter_upwards [(hm x).2,h.1,h.2] with p hp ha hb
    simp [hp,ha,hb,fz,Complex.real_smul]

lemma split_direction (L : XY →L[ℝ] ℝ) (v : XY) :
    L v = v.1 * L (1,0) + v.2 * L (0,1) := by
  have h : v.1 • ((1,0) : XY) + v.2 • ((0,1) : XY) = v := by simp
  simpa only [map_add,map_smul,smul_eq_mul] using congrArg L h.symm

theorem flux_test (hm : FluxActs u M) (h : RealPair x (localized u F) (localized u G))
    (l : ℂ →L[ℝ] ℝ) (φ : Probe) :
    l (fluxD M x φ) = -correction u F G (probe l φ) := by
  refine (div_test (flux_rep hm h) l φ).trans ?_
  unfold correction
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  unfold gradientPair fluxTest fx fz
  rw [split_direction _ (defectX u q),split_direction _ (defectZ u q)]
  ring

theorem drift_test (hd : DriftActs u ε D) (h : IsRealRep x.1 (localized u F))
    (l : ℂ →L[ℝ] ℝ) (φ : Probe) :
    l ((realize 0 (D x)).1 φ) = labelDrift u ε F (probe l φ) := by
  have ha : IsRealRep (D x).1 (fun p => driftCoeff u ε p * localized u F p) := by
    filter_upwards [(hd x).1,h] with p hp ht
    simp [hp,ht,Complex.real_smul]
  rw [labelDrift_eq]
  exact probe_eval ha l φ

end Dust.Spectral
