import Ring.CloudLimit
import Ring.ChartBand

noncomputable section
open Dust.Finite Set MeasureTheory
namespace Dust.Spectral

/-- On the active cutoff band, the smooth coefficient integral represents
the signed physical field evaluated at the deformed target. -/
theorem cloud_rep {s : Set XY} [CompactSpace s]
    [IsFiniteMeasure (volume.comap (Subtype.val : s → XY))]
    {u : XY → XY} {w : XY → ℝ} {U : XY → Scalar} {t : ℝ} {n : ℕ}
    (hs : MeasurableSet s) (hw : Measurable w) (ht : 1 < t) (hn : t ≤ 2*n)
    (h : GoodProfile U) (p : C(s,XY) × C(s,ℝ)) (hp : p.1 ∈ positions s)
    (hx : ∀ i : s, p.1 i = deform u i) (hw' : ∀ i : s, p.2 i = w i)
    (hu : ∀ x, fderiv ℝ diskCutoff x ≠ 0 → u x = 0) :
    BandRep ht u (signedField u s w U)
      (cloud (volume.comap (Subtype.val : s → XY)) ((regular_profile h).lift_cont hn) p) := by
  intro x hx'
  have he : deform u (xy x) = xy x := by rw [deform,hu _ hx',add_zero]
  let f := fun i : XY => w i * sample (deform u) U i (xy x)
  have hv (i : s) : p.2 i * profile U (xy x,p.1 i) = f i := by
    rw [hx,hw',profile,masked,bandMask_one hx',one_mul]
    rfl
  have hc : Continuous (fun i : s => profile U (xy x,p.1 i)) := by
    apply continuous_iff_continuousAt.mpr
    intro i
    exact ((regular_profile h).smooth (xy x,p.1 i) (hp (mem_univ i))).continuousAt.comp
      (f := fun j : s => (xy x,p.1 j)) (continuous_const.prodMk p.1.continuous).continuousAt
  have hi : IntegrableOn f s := by
    apply (integrableOn_iff_comap_subtypeVal hs).mpr
    exact ((p.2.continuous.mul hc).congr hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [he, signedField_integral hs hw U _ hi, ← integral_subtype_comap hs,
    ← bandEval_apply,cloud_value _ (regular_profile h) ht hn p hp]
  have hsub := (integrableOn_iff_comap_subtypeVal hs).mp hi
  refine Eq.trans ?_ (Complex.ofRealCLM.integral_comp_comm hsub)
  apply integral_congr_ae
  filter_upwards with i
  change p.2 i • (↑(profile U (xy x,p.1 i)) : ℂ) = ↑(f i)
  rw [← hv i,Complex.ofReal_mul,Complex.real_smul]
end Dust.Spectral
#print axioms Dust.Spectral.cloud_rep
