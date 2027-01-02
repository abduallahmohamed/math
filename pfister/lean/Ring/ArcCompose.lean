import Ring.ArcPhysical
import Ring.LabelSmooth

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
namespace ArcComposition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Type) [TopologicalSpace K] [CompactSpace K]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private def labelLinear : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
  LinearMap.mk₂ ℝ
    (fun A u => ⟨fun k => A k (u k), A.continuous.clm_apply u.continuous⟩)
    (by intros; ext1; rfl)
    (by intros; ext1; rfl)
    (by intros; ext1; simp)
    (by intros; ext1; simp)

private theorem label_bound (A : C(K, E →L[ℝ] F)) (u : C(K, E)) :
    ‖labelLinear K A u‖ ≤ 1 * ‖A‖ * ‖u‖ := by
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    intro k
    exact ((A k).le_opNorm (u k)).trans
      (mul_le_mul (A.norm_coe_le_norm k) (u.norm_coe_le_norm k)
        (norm_nonneg (u k)) ((norm_nonneg (A k)).trans (A.norm_coe_le_norm k)))

set_option backward.isDefEq.respectTransparency false in
def labelApply : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂ (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
    (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (labelLinear K (E := E) (F := F)) 1
    (label_bound K (E := E) (F := F))

theorem labelApply_apply (A : C(K, E →L[ℝ] F)) (u : C(K, E)) (k : K) :
    labelApply K A u k = A k (u k) := rfl

variable {U : Set E} {K} [CompleteSpace F]

def positions (U : Set E) (K : Type) [TopologicalSpace K] := {u : C(K,E) | MapsTo u univ U}

omit [NormedSpace ℝ E] in
lemma positions_open (ho : IsOpen U) : IsOpen (positions U K) :=
  ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ho

variable {f : E → F}
open Classical in
def along (hf : ContinuousOn f U) (u : C(K,E)) : C(K,F) :=
  if h : u ∈ positions U K then
    ⟨f ∘ u,hf.comp_continuous u.continuous (fun x => h (mem_univ x))⟩
  else 0

omit [NormedSpace ℝ E] [CompactSpace K] [NormedSpace ℝ F] [CompleteSpace F] in
lemma along_apply (hf : ContinuousOn f U) {u : C(K,E)}
    (hu : u ∈ positions U K) (x : K) : along hf u x = f (u x) := by
  simp [along,hu]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
lemma along_cont (hf : ContinuousOn f U) :
    ContinuousOn (along hf) (positions U K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun p : positions U K × K => f (p.1.val p.2)) :=
    hf.comp_continuous (by fun_prop) (fun p => p.1.property (mem_univ p.2))
  exact hc.congr fun p => (along_apply hf p.1.property p.2).symm

lemma along_deriv (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {u : C(K,E)} (hu : u ∈ positions U K) :
    HasFDerivAt (along hf.continuousOn)
      (labelApply K (along (hf.fderiv_of_isOpen ho
        (show ∞ + 1 ≤ ∞ by simp)).continuousOn u)) u := by
  have hd := hf.fderiv_of_isOpen ho (show ∞ + 1 ≤ ∞ by simp)
  refine testing_deriv (fun x : K => ContinuousMap.evalCLM ℝ (M := F) x)
    (fun z h => ContinuousMap.ext h) (positions_open ho)
    ((labelApply K).continuous.comp_continuousOn (along_cont hd.continuousOn)) ?_ hu
  intro x v hv
  have h := (hf.differentiableOn (by simp) (v x) (hv (mem_univ x))).differentiableAt
    (ho.mem_nhds (hv (mem_univ x)))
  have d := h.hasFDerivAt.comp v (ContinuousMap.evalCLM ℝ (M := E) x).hasFDerivAt
  have he : (ContinuousMap.evalCLM ℝ (M := F) x).comp
      (labelApply K (along hd.continuousOn v)) =
      (fderiv ℝ f (v x)).comp (ContinuousMap.evalCLM ℝ (M := E) x) := by
    ext w
    simp [labelApply_apply,along_apply _ hv]
  rw [Function.comp_apply, he]
  apply d.congr_of_eventuallyEq
  filter_upwards [(positions_open ho).mem_nhds hv] with w hw
  exact along_apply _ hw x

theorem along_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (along hf.continuousOn) (positions U K) := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact along_cont _
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (positions_open ho)]
    refine ⟨fun _ hu => (along_deriv ho hf hu).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hd := hf.fderiv_of_isOpen ho (show ∞ + 1 ≤ ∞ by simp)
    have hl : ContDiff ℝ m (labelApply K (E := E) (F := F)) := ContinuousLinearMap.contDiff _
    have hc := hl.comp_contDiffOn (ih hd)
    apply hc.congr
    intro x hu
    exact
      (along_deriv ho hf hu).fderiv

end ArcComposition

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
/-- Local smooth composition on paths with a pointwise Fréchet derivative. -/
theorem arc_compose {U : Set OrbitState} (ho : IsOpen U) {F : OrbitState → OrbitState}
    (hf : ContDiffOn ℝ ∞ F U) {f : ArcPath} (hu : ∀ t, f t ∈ U) :
    ∃ G : ArcPath → ArcPath, ContDiffAt ℝ ∞ G f ∧ (∀ᶠ w in 𝓝 f, ContDiffAt ℝ ∞ G w) ∧
      (∀ᶠ g in 𝓝 f, ∀ t, G g t = F (g t)) ∧
      ∀ (v : ArcPath) t, fderiv ℝ G f v t = fderiv ℝ F (f t) (v t) := by
  have hp : f ∈ ArcComposition.positions U ArcTime := fun t _ => hu t
  have hn := (ArcComposition.positions_open ho).mem_nhds hp
  refine ⟨ArcComposition.along hf.continuousOn,
    (ArcComposition.along_smooth ho hf).contDiffAt hn,?_,?_,?_⟩
  · filter_upwards [hn] with w hw
    exact (ArcComposition.along_smooth ho hf).contDiffAt ((ArcComposition.positions_open ho).mem_nhds hw)
  · filter_upwards [hn] with g hg
    exact ArcComposition.along_apply _ hg
  · intro v t
    rw [(ArcComposition.along_deriv ho hf hp).fderiv,
      ArcComposition.labelApply_apply,ArcComposition.along_apply _ hp]

end Dust.Spectral
