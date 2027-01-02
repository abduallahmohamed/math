import Ring.BandLimit
import Ring.MassBound
import Ring.DiskForce

open Dust.Finite Set MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1400000

theorem chart_band {r A a b : ℝ} (hr : 1 < r-1) (hA : 0 ≤ A) (hu : a^2+b^2 ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[>] (0:ℝ),
    ∀ {u : XY → XY} {x : Pair} {w : XY → ℝ} {c : Coeff},
      ShapeRep hr u x → ‖x‖ < η → Represents hr c w → ‖c‖ ≤ A →
      let F := signedField (trim u) (closedRegion (3/2)) w
      ∃ v z, BandRep hr (trim u) (F (radialPart e a b)) v ∧
        BandRep hr (trim u) (F (flatPart a b)) z ∧ ‖v-z‖ < δ := by
  obtain ⟨η,hη,hT⟩ := trim_small hr zero_lt_one
  refine ⟨η,hη,?_⟩
  intro δ hδ
  let s := closedRegion (3/2)
  let C := ‖sobolevEmbed hr‖ * A
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (r-1)
  have ht : r-1 ≤ 2*(n:ℝ) := by linarith
  have hM : 0 ≤ C * volume.real s := mul_nonneg hC measureReal_nonneg
  filter_upwards [band_uniform hu hM ht hδ, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))]
    with e he he0 he1
  intro u x w c hx hs hw ha
  obtain ⟨_,hK,k,_,h⟩ := hT hx hs (Subset.rfl : s ⊆ closedRegion (3/2))
  have hm : MeasurableSet s := measurableSet_closedRegion _
  have hi : IntegrableOn w s := hw.continuous.continuousOn.integrableOn_compact
    (compact_closedRegion _)
  have hb (p : XY) : |w p| ≤ C := by
    obtain ⟨q,rfl⟩ := xy.surjective p
    have hv := ((sobolevEmbed hr c).norm_coe_le_norm q).trans
      (((sobolevEmbed hr).le_opNorm c).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
    simpa [hw q, Real.norm_eq_abs] using hv
  have hfin : volume s ≠ ⊤ := (compact_closedRegion _).measure_lt_top.ne
  have hy : Measurable (fun i : s => deform (trim u) i) :=
    h.toSmallChange.forward.continuous.measurable.comp measurable_subtypeVal
  let d : BandData (C * volume.real s) :=
    ⟨trim u,s,w,hy,hK,hm,hi,mass_bound _ hm hfin hi hb hy,
      mass_bound _ hm hfin hi.neg (fun p => by simpa using hb p) hy⟩
  have hr' : e ∈ Ioc (0:ℝ) (1/24) := ⟨he0,he1.le⟩
  exact ⟨_,_,d.test_rep hr ht (radialGood a b hr') (trim_band u),
    d.test_rep hr ht (flatGood a b) (trim_band u),he hr' d⟩
end Dust.Spectral
