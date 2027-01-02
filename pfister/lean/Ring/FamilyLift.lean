import Ring.ArcCompose
import Ring.FieldPatch
import Ring.LocalGain

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E × Space → ℝ}

private theorem family_restrict {K : Type} [TopologicalSpace K] [CompactSpace K]
    (u : C(K,Space)) (hf : ContDiff ℝ ∞ F) :
    ∃ Z : E → C(K,ℝ), ContDiff ℝ ∞ Z ∧ ∀ y x, Z y x = F (y,u x) := by
  let C₀ : (E × Space) →L[ℝ] C(K,E × Space) :=
    { toFun := ContinuousMap.const K
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      cont := by fun_prop }
  let g : C(K,E × Space) := ⟨fun x => (0,u x),by fun_prop⟩
  let G := fun y : E => C₀ (y,0) + g
  have hg : ContDiff ℝ ∞ G :=
    (C₀.contDiff.comp (contDiff_id.prodMk contDiff_const)).add contDiff_const
  have hm (y : E) : G y ∈ ArcComposition.positions univ K := fun _ _ => mem_univ _
  have hs := ArcComposition.along_smooth (K := K) isOpen_univ hf.contDiffOn
  refine ⟨_, contDiffOn_univ.mp (hs.comp hg.contDiffOn (fun y _ => hm y)), ?_⟩
  intro y x
  rw [Function.comp_apply,ArcComposition.along_apply _ (hm y)]
  change F ((y,0) + (0,u x)) = _
  simp

private theorem family_extend {K : Type} [TopologicalSpace K] [CompactSpace K]
    (q : C(Space,K)) : ∃ B : C(K,ℝ) →L[ℝ] spatialAmp, ∀ f p, B f p = f (q p) := by
  let T : C(K,ℝ) →ₗ[ℝ] spatialAmp := {
    toFun := fun f => BoundedContinuousFunction.mkOfBound (f.comp q) (‖f‖ + ‖f‖)
      (fun p r => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)))
    map_add' := by intros; ext; rfl
    map_smul' := by intros; ext; rfl }
  have hb (f : C(K,ℝ)) : ‖T f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p => f.norm_coe_le_norm (q p)
  exact ⟨T.mkContinuous _ hb,fun _ _ => rfl⟩

private theorem family_zero (hf : ContDiff ℝ ∞ F) (hz : ∀ y x, 2 < radial x → F (y,x) = 0) :
    ∃ z : E → Coeff, ContDiff ℝ ∞ z ∧ ∀ y, LocalRep 0 (z y) (fun x => F (y,x)) := by
  let K := Metric.closedBall (0 : Space) 4
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let P := fun x : Space => (4 / max 4 ‖x‖) • x
  have hp (x : Space) : P x ∈ K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold P
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hP : Continuous P :=
    (continuous_const.div ((continuous_const (y := (4:ℝ))).max continuous_norm) (fun _ => by positivity)).smul
      continuous_id
  let q : C(Space,K) := ⟨fun x => ⟨P x,hp x⟩,hP.subtype_mk hp⟩
  obtain ⟨A,hA,he⟩ := family_restrict (K:=K) ⟨Subtype.val,continuous_subtypeVal⟩ hf
  obtain ⟨B,hB⟩ := family_extend q
  obtain ⟨χ,h₁,h₂⟩ := ball_cut (by norm_num : (0:ℝ) < 2)
  obtain ⟨T,hT⟩ := cut_l2_exists χ.smooth.continuous χ.compact
  refine ⟨T ∘ B ∘ A,T.contDiff.comp (B.contDiff.comp hA),fun y =>
    rep_zero ((hT (B (A y))).trans (Eventually.of_forall ?_))⟩
  intro p
  dsimp only
  rw [hB,he]
  change ((χ.val p.ofLp * F (y,P p.ofLp) : ℝ) : ℂ) = _
  rcases le_or_gt (radial p.ofLp) 4 with h|h
  · have hq : P p.ofLp = p.ofLp := by
      simp [P,max_eq_left ((space_norm_le_radial _).trans h)]
    rw [hq]
    rcases le_or_gt (radial p.ofLp) 2 with hu|hu
    · rw [h₁ _ hu,one_mul]
    · simp [hz y _ hu]
  · simp [h₂ _ (by linarith),hz y p.ofLp (by linarith)]

private theorem family_partial (hf : ContDiff ℝ ∞ F) (i : Index) :
    ContDiff ℝ ∞ (fun p : E × Space => partialD i (fun x => F (p.1,x)) p.2) := by
  let v := ContinuousLinearMap.inr ℝ E Space (spacePart (basis i))
  have he : (fun p : E × Space => partialD i (fun x => F (p.1,x)) p.2) =
      fun p => fderiv ℝ F p v := by
    funext p
    have h := ((hf.differentiable (by simp)) p).hasFDerivAt.comp (f := fun q => (p.1,q)) p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact DFunLike.congr_fun h.fderiv (spacePart (basis i))
  rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem family_partial_zero (hz : ∀ y x, 2 < radial x → F (y,x) = 0) (i : Index) :
    ∀ y x, 2 < radial x → partialD i (fun p => F (y,p)) x = 0 := by
  intro y x hx
  have h : (fun p => F (y,p)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [radial_cont.continuousAt.eventually (lt_mem_nhds hx)] with p hp
    exact hz y p hp
  simp [partialD,h.fderiv_eq (𝕜 := ℝ)]

private theorem family_even (hf : ContDiff ℝ ∞ F) (hz : ∀ y x, 2 < radial x → F (y,x) = 0)
    (n : ℕ) :
    ∃ z : E → Coeff, ContDiff ℝ ∞ z ∧ ∀ y, LocalRep (2*n) (z y) (fun x => F (y,x)) := by
  induction n generalizing F with
  | zero => simpa using family_zero hf hz
  | succ n ih =>
    let L := fun p : E × Space => spaceLap (fun x => F (p.1,x)) p.2
    have hl : ContDiff ℝ ∞ L := ContDiff.sum fun i _ =>
      family_partial (family_partial hf i.succ) i.succ
    have hlz : ∀ y x, 2 < radial x → L (y,x) = 0 := by
      intro y x hx
      exact Finset.sum_eq_zero fun i _ =>
        family_partial_zero (F := fun p : E × Space => partialD i.succ (fun q => F (p.1,q)) p.2)
          (family_partial_zero hz i.succ) i.succ y x hx
    obtain ⟨A,hA,ha⟩ := family_zero hf hz
    obtain ⟨B,hB,hb⟩ := ih hl hlz
    let T := lapLift (2*↑(n+1:ℕ)) (n := n+1) le_rfl
    refine ⟨fun y => T (A y,B y),T.contDiff.comp (hA.prodMk hB),?_⟩
    intro y
    have hc : HasCompactSupport (fun x => F (y,x)) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2)
      intro p hp
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (space_norm_le_radial p).trans (le_of_not_gt fun h => hp (hz y p h))
    apply lapLift_spec le_rfl ((hf.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id))
      hc (ha y)
    rw [show (2:ℝ)*↑(n+1:ℕ)-2 = 2*n by push_cast; ring]
    exact hb y

theorem family_lift (hf : ContDiff ℝ ∞ F) (hz : ∀ y x, 2 ≤ radial x → F (y,x) = 0) (s : ℝ) :
    ∃ z : E → Coeff, ContDiff ℝ ∞ z ∧ ∀ y, LocalRep s (z y) (fun x => F (y,x)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt s
  have hs : s ≤ 2*n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨A,hA,ha⟩ := family_even hf (fun y x h => hz y x h.le) n
  exact ⟨lower hs ∘ A,(lower hs).contDiff.comp hA,fun y => rep_lower (ha y) hs⟩

theorem family_lift_eval (hf : ContDiff ℝ ∞ F) (hz : ∀ y x, 2 ≤ radial x → F (y,x) = 0)
    {s : ℝ} (hs : 3/2 < s) : ∃ z : E → Coeff, ContDiff ℝ ∞ z ∧
      ∀ y (p : Domain), sobolevEmbed hs (z y) p = (F (y,p.ofLp) : ℂ) := by
  obtain ⟨z,hz',he⟩ := family_lift hf hz s
  exact ⟨z,hz',fun y => rep_value (he y) hs (hf.continuous.comp (continuous_const.prodMk continuous_id))⟩

end Dust.Spectral.Spatial
