import Ring.HMatch
import Ring.HOpZero
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000

variable {r : ℝ} {χ : ShiftCut r} {c : Coeff}

theorem h_vacuum_rep (hχ : ∀ x, 1 ≤ radial x → χ.val x = 0)
    (hc : ∀ x, radial x ≤ 1 → hRead x (hPure c) = 1)
    (ho : ∀ x, 2 ≤ radial x → hRead x (hPure c) = 0)
    {κ : Space → ℝ} (hk : Continuous κ) (hi : ∀ x, radial x ≤ 2 → κ x = 1)
    {a : ZoomData} {y : Space × Changes} (hr : HMatch χ a y) (hr₀ : HMatch χ a 0)
    (δ : ℝ) (H : Metric) (p : Space) (ρ : ℝ) (ha : a.1 = frozenData δ H p)
    (hm : ∀ d, MatchesZoom κ p ρ (slotsOf H d) (a.2 d))
    (hg : ∀ d, ContDiff ℝ 4 (slotsOf H d))
    (hu : ∀ d, LocalRep 4 (y.2 d) (shiftDiff χ p ρ (slotsOf H d) (ρ • y.1)))
    (d : Slots) : LocalRep 2 (hVacuum χ c a y d)
      (fun x => vacuumDiff χ δ y.1 (zoom p ρ H)
        (shiftMetric χ p ρ H (ρ • y.1)) x d.1 d.2) := by
  let V := shiftMetric χ p ρ H (ρ • y.1)
  have hv (b : Slots) : ContDiff ℝ 2 (slotsOf V b) := by
    have ht : ContDiff ℝ 2 (fun x : Space => (ρ • y.1,x)) := contDiff_const.prodMk contDiff_id
    exact ((shift_diff_four χ p ρ (hg b)).of_le (by norm_num)).comp
      (f:=fun x => (ρ • y.1,x)) ht
  apply rep_embed (by norm_num)
  intro q
  let x := q.ofLp
  change sobolevEmbed (s:=2) (by norm_num) (hVacuum χ c a y d) (WithLp.toLp 2 x) =
    (vacuumDiff χ δ y.1 (zoom p ρ H) V x d.1 d.2 : ℂ)
  rw [h_vacuum_read]
  have hz (hx : 1 < radial x) : vacuumDiff χ δ y.1 (zoom p ρ H) V x d.1 d.2 = 0 :=
    vacuum_diff_outer hχ δ y.1 p ρ H _ x hx _ _
  by_cases hx : radial x ≤ 2
  · rw [hr κ x δ H V p ρ hk (hi x hx) ha hm hg hu hv,
        h_match_origin χ hr₀ hk (hi x hx) ha hm hg,← Complex.ofReal_sub]
    change hRead x (hPure c) * (vacuumDiff χ δ y.1 (zoom p ρ H) V x d.1 d.2 : ℂ) = _
    rcases le_or_gt (radial x) 1 with h|h
    · rw [hc x h,one_mul]
    rw [hz h,Complex.ofReal_zero,mul_zero]
  rw [ho x (le_of_not_ge hx),zero_mul,hz (by linarith),Complex.ofReal_zero]

private theorem vacuum_section {S : VacuumOp} {a : ZoomData}
    (h : ContDiffAt ℝ ∞ (Function.uncurry S) (a,(0,0))) :
    ContDiffAt ℝ ∞ (S a) (0,0) := by
  have ht : ContDiffAt ℝ ∞ (fun y : Space × Changes => (a,y)) (0,0) :=
    contDiffAt_const.prodMk contDiffAt_id
  exact h.comp (f:=fun y => (a,y)) (0,0) ht

private theorem vacuum_restrict {S : VacuumOp}
    (h : ContDiffAt ℝ ∞ (Function.uncurry S) (0,0)) :
    ContDiffAt ℝ 1 (fun z : ZoomData × Changes => S z.1 (0,z.2)) (0,0) := by
  have ht : ContDiffAt ℝ 1 (fun z : ZoomData × Changes => (z.1,((0:Space),z.2))) (0,0) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact (h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp
    (f:=fun z : ZoomData × Changes => (z.1,((0:Space),z.2))) (0,0) ht

theorem h_models (hχ : ∀ x, 1 ≤ radial x → χ.val x = 0)
    (hc : ∀ x, radial x ≤ 1 → hRead x (hPure c) = 1)
    (ho : ∀ x, 2 ≤ radial x → hRead x (hPure c) = 0)
    (hr : ∀ᶠ z in 𝓝 ((0:ZoomData),(0:Space × Changes)), HMatch χ z.1 z.2)
    (hs : ∀ᶠ z in 𝓝 ((0:ZoomData),(0:Space × Changes)),
      ContDiffAt ℝ ∞ (Function.uncurry (hVacuum χ c)) z) :
    VacuumModel χ := by
  obtain ⟨κ,hi,he⟩ := ball_cut (show (0:ℝ) < 2 by norm_num)
  refine ⟨κ.val,hVacuum χ c,κ.smooth.of_le (by simp),hi,
    fun x hx => he x (by linarith),?_,?_,Eventually.of_forall (h_op_zero χ c)⟩
  · have ht := hr.and hs
    rw [nhds_prod_eq] at ht
    obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp ht
    filter_upwards [hA] with a ha
    have h₀ := hAB (Set.mk_mem_prod ha (mem_of_mem_nhds hB))
    refine ⟨vacuum_section (S:=hVacuum χ c) (a:=a) h₀.2,?_⟩
    filter_upwards [hB] with y hy
    exact h_vacuum_rep hχ hc ho κ.smooth.continuous hi (hAB (Set.mk_mem_prod ha hy)).1 h₀.1
  · exact vacuum_restrict (S:=hVacuum χ c) hs.self_of_nhds

end Dust.Spectral.Spatial
