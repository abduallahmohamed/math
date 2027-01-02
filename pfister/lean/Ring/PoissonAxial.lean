import Ring.SourceCertificate

noncomputable section
open MeasureTheory Real
namespace Dust.Spectral
set_option maxHeartbeats 1000000

lemma grav_spin_sub (θ : ℝ) (x y : Space) :
    gravKernel (spin θ x - spin θ y) = gravKernel (x-y) := by
  unfold gravKernel radial
  congr 2
  simp [radiusSq,Dust.xy,spin,rotation]
  linear_combination ((x 0-y 0)^2 + (x 1-y 1)^2) * cos_sq_add_sin_sq θ

theorem poisson_pairing {C : ℝ} {B : Metric} (hc : 0 ≤ C) (hb : DecaySource C B)
    (x : Space) (v w : Vec) :
    pairing (poissonMetric B x) v w =
      -(∫ y, gravKernel (x-y) * pairing (B y) v w) / (4*π) := by
  let f := fun (i j : Index) (y : Space) => gravKernel (x-y) * B y i j * v i * w j
  have hf (i j : Index) : Integrable (f i j) := by
    have h := newton_finite (K:=gravKernel) (b:=fun y => B y i j) (by decide : 1 ≤ 2) hc
      radial_cont.measurable.inv (hb i j).1.measurable grav_bound (hb i j).2 x
    exact (h.mul_const (v i)).mul_const (w j)
  have he (y : Space) :
      gravKernel (x-y) * pairing (B y) v w = ∑ i, ∑ j, f i j y := by
    simp only [pairing,Finset.mul_sum,← mul_assoc,f]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hf _ j)]
  simp only [pairing,poissonMetric,rawPotential,f,integral_mul_const,
    ← Finset.sum_div,Finset.sum_neg_distrib,div_mul_eq_mul_div,neg_mul]

theorem poisson_axial {C : ℝ} {B : Metric} (hc : 0 ≤ C) (hb : DecaySource C B)
    (ha : AxialMetric B) : AxialMetric (poissonMetric B) := by
  intro θ x v w
  have hm : Measurable (fun y =>
      gravKernel (spin θ x-y) * pairing (B y) (liftSpin θ v) (liftSpin θ w)) := by
    apply Measurable.mul
    · exact (radial_cont.comp (continuous_const.sub continuous_id)).measurable.inv
    · change Measurable (fun y => pairing (B y) (liftSpin θ v) (liftSpin θ w))
      unfold pairing
      exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((hb i j).1.mul continuous_const).mul continuous_const)).measurable
  rw [poisson_pairing hc hb,poisson_pairing hc hb,← integral_spin hm θ]
  simp only [grav_spin_sub,ha θ]

end Dust.Spectral
