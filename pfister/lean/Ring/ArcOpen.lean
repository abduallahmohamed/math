import Ring.ArcPhysical

noncomputable section
open Dust.Finite Dust.Clock Set MeasureTheory
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1100000

/-- The full arc stays in one open set of smooth states. Compactness of the
source supplies simultaneous separation from every label at each target. -/
theorem arc_open_all {u : XY → XY} {k : NNReal} {e : ℝ}
    (hc : LocalChart u k (closedRegion (3/2))) (he : e ∈ Ioc (0:ℝ) (1/24))
    (t : ℝ) {r : ℝ} (hr : r ∈ Ioc (3/2:ℝ) 2) :
    ∃ U : Set OrbitState, IsOpen U ∧ ContDiffOn ℝ ∞ (arcRhs e t r u) U ∧
      ∀ s : ℝ, (deform u (turnXY s (r,0)),velocity (deform u) (turnXY s (r,0))) ∈ U := by
  let K := ↥(closedRegion (3/2))
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compact_closedRegion _)
  let Y := fun y : K => deform u y.val
  have hy : Continuous Y := hc.forward.continuous.comp continuous_subtypeVal
  let D : Set XY := {x | ∀ i : K, (x,Y i) ∈ pairDomain}
  have hd : IsOpen D := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    have hp : {x} ×ˢ range Y ⊆ pairDomain := by
      rintro ⟨p,q⟩ ⟨hp,hq⟩
      obtain rfl : p = x := hp
      obtain ⟨i,rfl⟩ := hq
      exact hx i
    obtain ⟨A,B,ha,_,ha',hb',hd'⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_range hy) pair_open hp
    exact ⟨A,fun _ h i => hd' ⟨h,hb' (mem_range_self i)⟩,ha,singleton_subset_iff.mp ha'⟩
  let R : Set XY := {x | 0 < 1 + e*x.1}
  have ho : IsOpen R := isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul continuous_fst))
  refine ⟨Prod.fst ⁻¹' (D ∩ R),(hd.inter ho).preimage continuous_fst,?_,?_⟩
  · intro z hz
    have hsep : ∀ i : K, (z.1,Y i) ∈ pairDomain := hz.1
    have hn : 0 < 1 + e*z.1.1 := hz.2
    have field (a b : ℝ) : ContDiffAt ℝ ∞
        (signedField u (closedRegion (3/2)) density (radialPart e a b)) z.1 := by
      let := density_finite
      let := neg_density_finite
      exact (off_source (labelMass _ (posWeight density)) hy _ (radial_smooth_pair a b he)
        _ hsep).sub (off_source (labelMass _ (posWeight (-density))) hy _
          (radial_smooth_pair a b he) _ hsep)
    have hs : ContDiffAt ℝ ∞ (fun p : XY => (t / (1+e*p.1)^3,(0:ℝ))) z.1 := by
      fun_prop (disch := exact pow_ne_zero _ hn.ne')
    have ha : ContDiffAt ℝ ∞ (collarAccel e t r u) z.1 :=
      (contDiffAt_const (c := (speedSq (r,0))⁻¹)).smul
        (hs.sub ((field 1 0).prodMk (field 0 1)))
    exact (contDiffAt_snd.prodMk (ha.comp (f := Prod.fst) z contDiffAt_fst)).contDiffWithinAt
  · intro s
    have hr' : r ∈ Ioc (0:ℝ) 2 := ⟨by linarith [hr.1],hr.2⟩
    have hx := turned_mem hr' s
    have hs : 3/2 < rad (turnXY s (r,0)) := by
      rw [rad_turnXY]
      simpa [rad,Real.sqrt_sq hr'.1.le] using hr.1
    exact ⟨collar_pair hc hx hs,lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (chart_radius hc he hx)⟩

theorem arc_open {u : XY → XY} {k : NNReal} {e : ℝ}
    (hc : LocalChart u k (closedRegion (3/2))) (he : e ∈ Ioc (0:ℝ) (1/24))
    (t : ℝ) {r : ℝ} (hr : r ∈ Ioc (3/2:ℝ) 2) :
    ∃ U : Set OrbitState, IsOpen U ∧ ContDiffOn ℝ ∞ (arcRhs e t r u) U ∧
      ∀ s, arcOrbit u r s ∈ U := by
  obtain ⟨U,ho,hs,hu⟩ := arc_open_all hc he t hr
  exact ⟨U,ho,hs,fun s => hu s.val⟩

end Dust.Spectral
