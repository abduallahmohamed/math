import Ring.SourceRange
import Ring.TraceEnergy
import Ring.LocalGain

noncomputable section
open MeasureTheory Filter Topology
namespace Dust.Spectral.Spatial
variable {E : Type} [TopologicalSpace E] {x : E} {f : E → Space → ℝ}

private theorem correction_compact {g : Space → ℝ}
    (hz : ∀ p, 8 < radial p → g p = 0) : HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 8)
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (space_norm_le_radial p).trans (le_of_not_gt fun h => hp (hz p h))

private theorem correction_coeff
    (hc : ∀ᶠ y in 𝓝 x, Continuous (f y) ∧ ∀ p, 8 < radial p → f y p = 0)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ y in 𝓝 x, ∀ p, radial p ≤ 8 → |f y p| ≤ η) :
    ∃ a : E → Coeff, Tendsto a (𝓝 x) (𝓝 0) ∧ ∀ᶠ y in 𝓝 x, LocalRep 0 (a y) (f y) := by
  classical
  let a := fun y => if h : ∃ z, LocalRep 0 z (f y) then h.choose else 0
  have ha : ∀ᶠ y in 𝓝 x, LocalRep 0 (a y) (f y) := by
    filter_upwards [hc] with y hy
    have h := compact_coeff hy.1 (correction_compact hy.2)
    simpa only [a,dite_eq_left h] using h.choose_spec
  let K := {p : Space | radial p ≤ 8}
  have hk : IsCompact K := (isCompact_closedBall (0 : Space) 8).of_isClosed_subset
    (isClosed_le radial_cont continuous_const) fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (space_norm_le_radial p).trans hp
  refine ⟨a,Metric.tendsto_nhds.mpr ?_,ha⟩
  intro ε hε
  have ht : Tendsto (fun t : ℝ => t^2 * volume.real K) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t^2 * volume.real K) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨η,hη,hsmall⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually_lt_const (show 0 < ε^2 by positivity))).exists
  filter_upwards [ha,hc,hu η hη] with y hy hcy hηy
  have hz (p : Space) (hp : p ∉ K) : (f y p)^2 = 0 := by
    rw [hcy.2 p (lt_of_not_ge hp),zero_pow (by decide : 2 ≠ 0)]
  have hb : ‖a y‖^2 ≤ η^2 * volume.real K := by
    rw [rep_energy hy,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
    intro p hp
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hηy p hp) 2
  rw [dist_zero_right]
  nlinarith [hb.trans_lt hsmall]

private theorem correction_lap {g : Space → ℝ} (hd : ContDiff ℝ 2 g)
    (hz : ∀ p, 4 ≤ radial p → g p = 0) :
    Continuous (spaceLap g) ∧ ∀ p, 8 < radial p → spaceLap g p = 0 := by
  constructor
  · exact continuous_finsetSum _ fun i _ =>
      partial_continuous ((hd.fderiv_right (by norm_num)).clm_apply contDiff_const) i
  intro p hp
  have hn : p ∉ tsupport g := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [radial_cont.continuousAt.eventually
      (lt_mem_nhds (show 4 < radial p by linarith))] with z h
    exact hz z h.le
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => hn (tsupport_fderiv_apply_subset ℝ (spacePart (basis i.succ))
    (tsupport_fderiv_apply_subset ℝ (spacePart (basis i.succ)) h))

/-- On a fixed compact support, uniform smallness of a correction and its
Laplacian controls the order-three weighted source norm. -/
theorem compact_correction
    (hc : ∀ᶠ y in 𝓝 x, ContDiff ℝ 2 (f y) ∧ ∀ p, 4 ≤ radial p → f y p = 0)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ y in 𝓝 x, ∀ p, radial p ≤ 8 →
      |f y p| ≤ η ∧ |spaceLap (f y) p| ≤ η) :
    ∃ A : E → weightedSource (s := 3) (by norm_num) 8,
      Tendsto A (𝓝 x) (𝓝 0) ∧ ∀ᶠ y in 𝓝 x, sourceField (amplitude _ _ (A y)) = f y := by
  classical
  have h₀ : ∀ᶠ y in 𝓝 x, Continuous (f y) ∧ ∀ p, 8 < radial p → f y p = 0 :=
    hc.mono fun _ h => ⟨h.1.continuous,fun p hp => h.2 p (by linarith)⟩
  obtain ⟨a,ta,ha⟩ := correction_coeff h₀
    (fun η hη => (hu η hη).mono fun _ h p hp => (h p hp).1)
  obtain ⟨b,tb,hb⟩ := correction_coeff (f := fun y => spaceLap (f y))
    (hc.mono fun _ h => correction_lap h.1 h.2)
    (fun η hη => (hu η hη).mono fun _ h p hp => (h p hp).2)
  let T := lapLift 2 (n := 1) (by norm_num)
  let z := fun y => T (a y,b y)
  have tz : Tendsto z (𝓝 x) (𝓝 0) := by
    have ht : Tendsto (fun y => (a y,b y)) (𝓝 x) (𝓝 0) := ta.prodMk_nhds tb
    rw [← T.map_zero]
    exact (T.continuous.tendsto 0).comp ht
  let hs : (3:ℝ)/2 < 3-1 := by norm_num
  have he : ∀ᶠ y in 𝓝 x, ∀ p : Domain, sobolevEmbed hs (z y) p = (f y p.ofLp : ℂ) := by
    filter_upwards [ha,hb,hc,h₀] with y hya hyb hy hy₀
    have hrep : LocalRep 2 (z y) (f y) := lapLift_spec (n := 1) (by norm_num) hy.1
      (correction_compact hy₀.2) hya (by simpa using hyb)
    rw [show (2:ℝ) = 3-1 by norm_num] at hrep
    exact rep_value hrep hs hy.1.continuous
  let M := realShell hs 8
  let w : E → M := fun y => if h : (z y,0) ∈ M then ⟨(z y,0),h⟩ else 0
  have hw : ∀ᶠ y in 𝓝 x, (w y).val = (z y,0) := by
    filter_upwards [hc,he] with y hy h
    have hm : (z y,0) ∈ M := by
      refine ⟨?_, fun p => by simp [h]⟩
      intro j p hl _
      have hd := dyad_bound (by norm_num : (1:ℝ) ≤ 8) j
      have hh : 4 ≤ radial (dyad 8 j • p.ofLp) := by
        rw [radial_scale,abs_of_nonneg (by linarith : 0 ≤ dyad 8 j)]
        exact (show 4 ≤ dyad 8 j by linarith).trans
          (le_mul_of_one_le_right (by linarith) hl)
      simp [h,WithLp.ofLp_smul,hy.2 _ hh]
    simp [w,hm]
  have tw : Tendsto w (𝓝 x) (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    exact (tz.prodMk_nhds (tendsto_const_nhds (x := (0 : Shells)))).congr' (hw.mono fun _ h => h.symm)
  obtain ⟨L,hL⟩ := source_inverse hs (by norm_num : (1:ℝ) ≤ 8)
  refine ⟨L ∘ w,by simpa only [map_zero] using (L.continuous.tendsto 0).comp tw,?_⟩
  filter_upwards [hw,he] with y hy h
  funext p
  apply Complex.ofReal_injective
  have hz : (L (w y)).val.1.val.2 = z y := congrArg Prod.fst ((hL (w y)).trans hy)
  have hs' := source_rep hs (L (w y)).val.1 (WithLp.toLp 2 p)
  rw [hz,h] at hs'
  exact hs'.symm

end Dust.Spectral.Spatial
