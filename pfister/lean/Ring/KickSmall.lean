import Ring.DiskGradientRead
import Ring.KickRead
import Ring.KickChain
import Ring.KickFamily
noncomputable section
open Dust.Finite Dust.Clock MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 430000
variable {s ε : ℝ} {Y : XY → XY}

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : 1 < s} {z : StateAt k} {hs : 3/2 < s-1}
    {v : ℝ × StateAt k → Motion hs} {φ : ℝ × StateAt k → SourceArray hs 8}

def kickBlock (r : ℝ) (K : XY → XY → XY) (p : XY) : ArcMatrix :=
  (-(speedSq (r,0))⁻¹ * Real.sqrt (speedSq (r,0))) •
    fderiv ℝ (fun v => K v p) 0

def velocityBlock (r : ℝ) (W : XY → XY) (p : XY) : ArcMatrix :=
  (Real.sqrt (speedSq (r,0)))⁻¹ • fderiv ℝ (sectionVelocity W) p

theorem velocity_c1 {W : XY → XY} (h : ContDiff ℝ 2 (deform W)) :
    ContDiff ℝ 1 (sectionVelocity W) := by
  have hs : ContDiff ℝ 1 (fun a => Real.sqrt (speedSq a)) :=
    (speed_smooth.sqrt (fun a => (clock_positive a).ne')).of_le (by simp)
  exact hs.smul ((h.fderiv_right (by norm_num)).clm_apply (contDiff_snd.neg.prodMk contDiff_fst))

theorem SolvedTube.kick_small
    (h : SolvedTube hs 8 ε ((0:ℝ),z) (stateChart k Y z) Prod.fst (fun y => y.2.2) v φ)
    (he : ε ∈ Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (hp : 0 < z.2) (ha : 1 < s-2) (hn : ∃ n : ℕ, s = n)
    (heq : EqOn Y (vectorValue k (positionPart k z)) (closedRegion 2))
    {δ : ℝ} (hd : 0 < δ) {S : Set ArcMatrix} (hS : S ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 ((0:ℝ),z), ∀ c : CollarKey,
      let W := stateChart k Y z y
      let K := kickForce y.1 ε y.2.2 W (physicalBranch hs 8 (v y) (φ y))
      let A := kickBlock c.1.val K (arcLabel c)
      ‖A‖ ≤ δ/2 ∧ A.comp (velocityBlock c.1.val W (arcLabel c)) ∈ S := by
  let x := ((0:ℝ),z)
  let W := stateChart k Y z
  let K := fun q : (ℝ × StateAt k) × XY =>
    kickForce q.1.1 ε q.1.2.2 (W q.1) (physicalBranch hs 8 (v q.1) (φ q.1)) q.2
  have h0 : ∀ w p, p ∈ closedRegion 2 → K (x,w) p = K (x,0) p := by
    intro w p hm
    have hr : rad p ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by
      change p.1^2+p.2^2 ≤ (2:ℝ)^2 at hm
      linarith⟩
    exact kick_zero he.1 (meridian_positive h.baseline he hr) hp _ w
  obtain ⟨h1,h2⟩ := h.kick_family he hy hp ha hn heq
  obtain ⟨hv1,hv2⟩ := state_velocity ha hy heq
  let A := fun q : (ℝ × StateAt k) × CollarKey =>
    kickBlock q.2.1.val (fun w => K (q.1,w)) (arcLabel q.2)
  let V := fun q : (ℝ × StateAt k) × CollarKey =>
    velocityBlock q.2.1.val (W q.1) (arcLabel q.2)
  let P := {q | ‖A q‖ ≤ δ/2 ∧ (A q).comp (V q) ∈ S}
  have hi : ({x} : Set (ℝ × StateAt k)) ×ˢ (univ : Set CollarKey) ⊆ interior P := by
    rintro ⟨y,c⟩ ⟨rfl : y = x,_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hc : Continuous (fun q : (ℝ × StateAt k) × CollarKey => speedSq (q.2.1.val,0)) :=
      speed_smooth.continuous.comp (by fun_prop)
    have hc' := hc.continuousAt (x := (x,c))
    have hA : Tendsto A (𝓝 (x,c)) (𝓝 0) := by
      have hq := (((hc'.inv₀ (clock_positive _).ne').neg.mul hc'.sqrt).tendsto).smul
        (kick_read (K := K) ha h1 h2 h0 c)
      rw [smul_zero] at hq
      exact hq
    have hV : ContinuousAt V (x,c) :=
      (hc'.sqrt.inv₀ (Real.sqrt_pos.mpr (clock_positive _)).ne').smul
        (disk_gradient_read (K := fun y => sectionVelocity (W y)) ha hv1 hv2
          (fun y => velocity_c1 (state_deform_c2 ha hy z y)) c)
    have cc : Continuous (fun p : ArcMatrix × ArcMatrix => p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    have hE := (cc.tendsto (0,V (x,c))).comp (hA.prodMk_nhds hV.tendsto)
    dsimp only at hE
    rw [ContinuousLinearMap.zero_comp] at hE
    have hh : ∀ᶠ q in 𝓝 (x,c), ‖A q‖ ≤ δ/2 :=
      hA.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact half_pos hd))
    exact hh.and (hE.eventually (eventually_mem_set.mpr hS))
  obtain ⟨T,R,hT,_,ht,hr,htr⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hi
  filter_upwards [hT.mem_nhds (ht (mem_singleton x))] with y hy'
  intro c
  exact interior_subset (htr (show (y,c) ∈ T ×ˢ R from ⟨hy',hr (mem_univ c)⟩))

end Dust.Spectral.Spatial
