import Ring.LabelApply
noncomputable section
open Set Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048
variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def positions (K : Type) [TopologicalSpace K] := {u : C(K,XY) | MapsTo u univ sourceOpen}

lemma positions_open : IsOpen (positions K) :=
  ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ source_open

variable {f : XY → F}
open Classical in
def along (hf : ContinuousOn f sourceOpen) (u : C(K,XY)) : C(K,F) :=
  if h : u ∈ positions K then
    ⟨f ∘ u,hf.comp_continuous u.continuous (fun x => h (mem_univ x))⟩
  else 0

omit [CompactSpace K] [NormedSpace ℝ F] [CompleteSpace F] in
lemma along_apply (hf : ContinuousOn f sourceOpen) {u : C(K,XY)}
    (hu : u ∈ positions K) (x : K) : along hf u x = f (u x) := by
  simp [along,hu]

omit [NormedSpace ℝ F] [CompleteSpace F] in
lemma along_cont (hf : ContinuousOn f sourceOpen) :
    ContinuousOn (along hf) (positions K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun p : positions K × K => f (p.1.val p.2)) :=
    hf.comp_continuous (by fun_prop) (fun p => p.1.property (mem_univ p.2))
  exact hc.congr fun p => (along_apply hf p.1.property p.2).symm

lemma along_deriv (hf : ContDiffOn ℝ ∞ f sourceOpen)
    {u : C(K,XY)} (hu : u ∈ positions K) :
    HasFDerivAt (along hf.continuousOn)
      (labelApply K (along (hf.fderiv_of_isOpen source_open
        (show ∞ + 1 ≤ ∞ by simp)).continuousOn u)) u := by
  have hd := hf.fderiv_of_isOpen source_open (show ∞ + 1 ≤ ∞ by simp)
  refine testing_deriv (fun x : K => ContinuousMap.evalCLM ℝ (M := F) x)
    (fun z h => ContinuousMap.ext h) positions_open
    ((labelApply K).continuous.comp_continuousOn (along_cont hd.continuousOn)) ?_ hu
  intro x v hv
  have h := (hf.differentiableOn (by simp) (v x) (hv (mem_univ x))).differentiableAt
    (source_open.mem_nhds (hv (mem_univ x)))
  have d := h.hasFDerivAt.comp v (ContinuousMap.evalCLM ℝ (M := XY) x).hasFDerivAt
  have he : (ContinuousMap.evalCLM ℝ (M := F) x).comp
      (labelApply K (along hd.continuousOn v)) =
      (fderiv ℝ f (v x)).comp (ContinuousMap.evalCLM ℝ (M := XY) x) := by
    ext w
    simp [labelApply_apply,along_apply _ hv]
  rw [Function.comp_apply, he]
  apply d.congr_of_eventuallyEq
  filter_upwards [positions_open.mem_nhds hv] with w hw
  exact along_apply _ hw x

theorem along_smooth (hf : ContDiffOn ℝ ∞ f sourceOpen) :
    ContDiffOn ℝ ∞ (along hf.continuousOn) (positions K) := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact along_cont _
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen positions_open]
    refine ⟨fun _ hu => (along_deriv hf hu).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hd := hf.fderiv_of_isOpen source_open (show ∞ + 1 ≤ ∞ by simp)
    have hl : ContDiff ℝ m (labelApply K (F := F)) := ContinuousLinearMap.contDiff _
    have hc := hl.comp_contDiffOn (ih hd)
    apply hc.congr
    intro x hu
    exact
      (along_deriv hf hu).fderiv
end Dust.Spectral
