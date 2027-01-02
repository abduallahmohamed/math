import Ring.NearSolve
import Ring.NearWeightedKernel
import Ring.CompactNewton

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1200000
variable {s : ℝ}

private theorem chain_lower (hs : 3/2 < s-1) (a : Coeff) (p : Domain) :
    sobolevEmbed hs (lower (by linarith : s-1 ≤ s) a) p =
      sobolevEmbed (by linarith : 3/2 < s) a p := by
  obtain ⟨f,hf,he⟩ := sobolevEmbed_represents (by linarith : 3/2 < s) a
  have h := sobolevEmbed_ae hs _ f ((lower_spec (by linarith : s-1 ≤ s) a).trans hf)
  exact congrFun (Measure.eq_of_ae_eq (h.symm.trans he)
    (sobolevEmbed hs _).continuous (sobolevEmbed _ a).continuous) p

private def chainRow (hs : 3/2 < s-1) (u v : Vec) (i : Fin 3) :=
  lower (by linarith : s-1 ≤ s) (v i) +
    ∑ k, strongMul hs (lower (by linarith : s-1 ≤ s) (v k)) (diff s i (u k))

private theorem chainRow_eval (hs : 3/2 < s-1) (u v : Vec) (i : Fin 3) (p : Domain) :
    sobolevEmbed hs (chainRow hs u v i) p =
      ∑ k, sobolevEmbed (by linarith : 3/2 < s) (v k) p * (1 + gradientMatrix hs u p) k i := by
  change _ = Matrix.vecMul (fun k => sobolevEmbed (by linarith : 3/2 < s) (v k) p)
    (1 + gradientMatrix hs u p) i
  rw [Matrix.vecMul_add,Matrix.vecMul_one,Pi.add_apply]
  simp only [chainRow,Matrix.vecMul,dotProduct,Fin.sum_univ_three,map_add,add_apply,
    strongMul_apply,chain_lower,gradientMatrix,Matrix.of_apply]

/-- The spatial derivative of the pulled potential includes the derivative of
the moving coordinates as well as the physical gradient. -/
theorem near_compact_chain (hs : 3/2 < s-1) :
    ∃ G : Motion hs × sourceSpace hs → Vec, (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ G z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ (b : sourceSpace hs) (i : Fin 3) (p : Domain),
        sobolevEmbed hs (G (u,b) i) p =
          (partialD i.succ (physicalNewton (movingDensity (canonicalChart hs) u b.val.1) ∘
            movedPoint (canonicalChart hs) u) p.ofLp : ℂ) := by
  refine ⟨fun z => chainRow hs z.1.val (gradientSolve hs z),?_,?_⟩
  · intro b
    filter_upwards [near_gradientSolve_smooth hs b] with w hg
    have hu : ContDiffAt ℝ ∞ (fun z : Motion hs × sourceSpace hs => z.1.val) w :=
      (Motion hs).subtypeL.contDiff.contDiffAt.comp _ contDiffAt_fst
    have h : ContDiff ℝ ∞ (fun z : Vec × Vec => chainRow hs z.1 z.2) := by
      rw [contDiff_pi]
      intro i
      unfold chainRow
      simp only [Fin.sum_univ_three]
      fun_prop
    exact h.contDiffAt.comp
      (f := fun z : Motion hs × sourceSpace hs => (z.1.val,gradientSolve hs z))
      w (hu.prodMk hg)
  let L := canonicalChart hs
  filter_upwards [gradientSolve_eq hs,moving_physical L] with u hu hf
  intro b i p
  let P := movedPoint L u
  let F := physicalNewton (movingDensity L u b.val.1)
  have hp : ContDiff ℝ 1 P := contDiff_id.add (L.smooth u)
  have hc : ChartRep hs u.val P := chart_of_values hs L u u.val (fun k q => real_values _ u k q)
  have he : spacePart (basis i.succ) = Pi.single i 1 := by
    ext j
    simp [spacePart,basis,Pi.single_apply]
  change sobolevEmbed hs (chainRow hs u.val (gradientSolve hs (u,b)) i) p =
    (fderiv ℝ (F ∘ P) p.ofLp (spacePart (basis i.succ)) : ℂ)
  rw [chainRow_eval, hc p,he,fderiv_comp _ ((hf b.val.1).1.differentiable one_ne_zero _)
    (hp.differentiable one_ne_zero _),ContinuousLinearMap.comp_apply,direction_spatial,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hu b k,Matrix.map_apply,LinearMap.toMatrix'_apply,Complex.ofReal_mul,mul_comm]
  rfl

theorem near_compact_newton (hs : 3/2 < s-1) (χ : FullCut) :
    ∃ A : Motion hs × sourceSpace hs → Coeff,
      (∀ b, ∀ᶠ z in 𝓝 (0,b), ContDiffAt ℝ ∞ A z) ∧
      ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ (b : sourceSpace hs) (p : Domain),
        sobolevEmbed (by linarith : 3/2 < s) (A (u,b)) p =
          ((χ.val p.ofLp * pulledNewton hs u b p.ofLp : ℝ) : ℂ) := by
  obtain ⟨G,hg,hG⟩ := near_compact_chain hs
  have ht : CompactEstimate hs s := by
    convert compact_estimate hs using 1
    ring
  obtain ⟨T,hT⟩ := ht χ
  let L := canonicalChart hs
  let K := (ContinuousLinearMap.id ℝ (Motion hs)).prodMap
    ((ContinuousLinearMap.fst ℝ _ _).comp (sourceSpace hs).subtypeL)
  refine ⟨fun z => T (movingNewton L (K z),G z),?_,?_⟩
  · intro b
    have hk : Tendsto K (𝓝 (0,b)) (𝓝 (0,b.val.1)) := K.continuous.continuousAt
    filter_upwards [hk.eventually (near_movingNewton_smooth L b.val.1),hg b] with z hm hz
    have hd : ContDiffAt ℝ ∞ K z := by unfold K; fun_prop
    exact T.contDiff.contDiffAt.comp z ((hm.comp (f := K) z hd).prodMk hz)
  filter_upwards [moving_physical L,hG] with u hu hv
  intro b p
  have hf : ContDiff ℝ 1 (pulledNewton hs u b) :=
    (hu b.val.1).1.comp (show ContDiff ℝ 1 (movedPoint L u) from contDiff_id.add (L.smooth u))
  have hm : CompactMatches hs (movingNewton L (K (u,b)), G (u,b)) (pulledNewton hs u b) :=
    ⟨hf,fun x => ((hu b.val.1).2 x).1,hv b⟩
  exact rep_value (hT _ _ hm) (by linarith) (χ.smooth.continuous.mul hf.continuous) p

end Dust.Spectral.Spatial
