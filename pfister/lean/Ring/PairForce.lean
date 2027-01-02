import Ring.PairSpatial
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n m : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

lemma pair_transfer {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : ℕ) (hk : 1 ≤ k) (L : E →L[ℝ] F) (M : V →L[ℝ] W) (H : E → V) (G : F → W)
    {X : XY → E} {Y : XY → F} (hx : ContDiffAt ℝ (↑(2*k-1 : ℕ)) X 0)
    (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (hc : ContDiffAt ℝ ∞ H (X 0) ∧ ContDiffAt ℝ ∞ G (L (X 0)) ∧
      ∀ᶠ y in 𝓝 (X 0), G (L y) = M (H y))
    (he : L ∘ X =ᶠ[𝓝 (0:XY)] Y) :
    pairJet k (G ∘ Y) - fderiv ℝ G (Y 0) (pairJet k Y) ∈ range M :=
  pairJet_remainder L M k hk hx hy he hc.1 hc.2.1 hc.2.2

lemma pair_lift {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (P : F →L[ℝ] V) (L : E →L[ℝ] V) {X : XY → E} {Y : XY → F}
    (hx : ContDiffAt ℝ (↑(2*k : ℕ)) X 0) (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (he : P ∘ Y =ᶠ[𝓝 (0:XY)] L ∘ X) :
    P (pairJet k Y) ∈ range L :=
  ⟨pairJet k X, (pairJet_lower L k hx (EventuallyEq.refl _ _)).trans
    (pairJet_lower P k hy he).symm⟩

theorem density_pair (k : ℕ) (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    {Y : XY → DiskInput bb} (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (hw : ∀ᶠ v in 𝓝 (0:XY), ∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) :
    (0,(diskArgs bb (pairJet k Y)).2) ∈ range (lowerInput ba bb h) := by
  let P : DiskInput bb →L[ℝ] DiskInput bb :=
    (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let X : XY → DiskInput ba := fun v => (0,shiftDensity ba (Finite.xy.symm v))
  have hx : ContDiff ℝ (↑(2*k : ℕ)) X := contDiff_const.prodMk
    (((shiftDensity_smooth ba).comp Finite.xy.symm.contDiff).of_le (WithTop.coe_le_coe.mpr le_top))
  refine pair_lift k P (lowerInput ba bb h) hx.contDiffAt hy ?_
  have ht : Tendsto Finite.xy.symm (𝓝 0) (𝓝 0) := by
    simpa using Finite.xy.symm.continuous.tendsto 0
  filter_upwards [hw,ht.eventually (shiftDensity_local ba)] with v hv hs
  refine Prod.ext (map_zero (lowerVector (show 1 < a by linarith) (show 1 < b by linarith) h)).symm ?_
  change (diskArgs bb (Y v)).2 = lowerWeight ba bb (by linarith) (shiftDensity ba (Finite.xy.symm v))
  apply weight_ext
  rw [lower_weight_value]
  exact funext fun p => (hv p).trans (by simpa using (hs p).symm)
theorem shape_pair (k : ℕ) (hk : 1 ≤ k) {ba : 1 < a-1} {bb : 1 < b-1} {h : b ≤ a}
    {hn : a ≤ 2*n} {hm : b ≤ 2*m} {e : ThinIndex}
    {X : XY → DiskInput ba} {Y : XY → DiskInput bb}
    (hx : ContDiffAt ℝ (↑(2*k-1 : ℕ)) X 0) (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (hc : CompatibleGravity ba bb h hn hm e (X 0))
    (he : lowerInput ba bb h ∘ X =ᶠ[𝓝 (0:XY)] Y)
    (hw : ∀ᶠ v in 𝓝 (0:XY), ∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    let G := physicalGravity bb hm e
    pairJet k (G ∘ Y) - fderiv ℝ G (Y 0) (changeShape bb (diskArgs bb (pairJet k Y)).1)
      ∈ range (lowerField ha hb h) := by
  intro ha hb G
  refine remove_lifted_part (lowerInput ba bb h) (lowerField ha hb h) (physicalGravity ba hn e)
    G hc he.eq_of_nhds.symm (density_pair k ba bb h hy hw) ?_
  let q : DiskInput bb := (0,(diskArgs bb (pairJet k Y)).2)
  have hp : changeShape bb (diskArgs bb (pairJet k Y)).1 +
      q = pairJet k Y :=
    Prod.ext (add_zero _) (zero_add _)
  rw [hp]
  exact pair_transfer k hk (lowerInput ba bb h) (lowerField ha hb h) (physicalGravity ba hn e) G hx hy hc he
theorem spin_pair_lift (k : ℕ) (hk : 1 ≤ k) {ba : 1 < a-1} {bb : 1 < b-1} {h : b ≤ a}
    {X : XY → DiskInput ba} {Y : XY → DiskInput bb}
    (hx : ContDiffAt ℝ (↑(2*k-1 : ℕ)) X 0) (hy : ContDiffAt ℝ (↑(2*k : ℕ)) Y 0)
    (he : lowerInput ba bb h ∘ X =ᶠ[𝓝 (0:XY)] Y) (e : ℝ) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ z w : motionGraph hb × ℝ,
    (diskArgs bb (Y 0)).1 = positionPart hb z →
    (diskArgs bb (pairJet k Y)).1 = positionPart hb w → w.2 = 0 →
    ‖diskMul ha (pathRadius ba e (X 0))‖ < 1 →
    ‖diskMul hb (radiusShift hb (e,z))‖ < 1 →
    pairJet k (pathSpin bb e z.2 ∘ Y) - fderiv ℝ (cubicSpin hb) (e,z) (0,w)
      ∈ range (lowerVector ha hb h) := by
  intro ha hb z w hz hw h0 hua hub
  rw [← pathSpin_deriv bb e _ _ z w hz hw h0 hub]
  have hb' : ‖diskMul hb (pathRadius bb e (lowerInput ba bb h (X 0)))‖ < 1 := by
    rw [show lowerInput ba bb h (X 0) = Y 0 from he.eq_of_nhds]
    unfold pathRadius
    rw [hz]
    exact hub
  refine pair_transfer k hk (lowerInput ba bb h) (lowerVector ha hb h)
    (pathSpin ba e z.2) (pathSpin bb e z.2) hx hy
    ⟨pathSpin_smooth ba e z.2 _ hua,pathSpin_smooth bb e z.2 _ hb',?_⟩ he
  filter_upwards [pathRadius_near ba e _ hua,
    ((lowerInput ba bb h).continuous.tendsto _).eventually (pathRadius_near bb e _ hb')]
    with v hv hv'
  apply vectorValue_ext
  intro x hx'
  rw [lowerVector_value _ _ _ _ hx',pathSpin_apply _ _ _ _ hv' _ hx',
    pathSpin_apply _ _ _ _ hv _ hx']
  have hvv : (diskArgs bb (lowerInput ba bb h v)).1 =
      lowerVector ha hb h (diskArgs ba v).1 := rfl
  rw [hvv]
  simp only [deform,lowerVector_value _ _ _ _ hx']

end Dust.Spectral
