import Ring.AngleBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

open scoped ContDiff
open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Dust.Finite

lemma angle_compact : IsCompact angleBox := by
  have h : IsClosed {q : Angular | 1 ≤ q.2.1^2 + q.2.2.1} :=
    isClosed_le continuous_const (by fun_prop)
  have eq : angleBox = (Icc (0:ℝ) (1/24) ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 4 ×ˢ Icc (0:ℝ) 2)
      ∩ {q : Angular | 1 ≤ q.2.1^2 + q.2.2.1} := by
    ext
    simp only [angleBox, mem_ofPred_eq, mem_inter_iff, mem_prod, and_assoc]
  rw [eq]
  exact (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_right h

lemma away_open : IsOpen away := by
  change IsOpen ({p : SpacePair | |p.1| < 10} ∩ ({p : SpacePair | |p.2.1| < 10} ∩ {p : SpacePair | 0 < p.2.1^2+p.2.2^2}))
  refine (isOpen_lt ?_ continuous_const).inter
    ((isOpen_lt ?_ continuous_const).inter (isOpen_lt continuous_const ?_))
  all_goals fun_prop

lemma data_cont : Continuous (fun p : ℝ × ℝ => angleData p.1 p.2) := by
  unfold angleData shrink scaledChord
  have h : ∀ p : ℝ × ℝ, √(1+p.2^2) ≠ 0 := by intro p; positivity
  fun_prop (disch := exact h _)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  {U : Set X}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def angleTerm (f : Angular → X → F) (e : ℝ) (p : X) (t : ℝ) : F :=
  if e*t ≤ 1 then (1+t^2)⁻¹ • f (angleData e t) p else 0

def angleAvg (f : Angular → X → F) (e : ℝ) (p : X) :=
  ∫ t in Ioi (0:ℝ), angleTerm f e p t

def AngleRegular (U : Set X) (f : Angular → X → F) : Prop :=
  ∀ q ∈ angleBox, ∀ p ∈ U, ContDiffAt ℝ ∞ (Function.uncurry f) (q,p)

variable {f : Angular → X → F} {p : X} {e : ℝ}

omit [LocallyCompactSpace X] in
lemma AngleRegular.diff (hf : AngleRegular U f) :
    AngleRegular U (fun q => fderiv ℝ (f q)) := by
  intro q hq p hp
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun r : Angular × X => f r.1))
      ((q,p),p) :=
    (hf q hq p hp).comp (f := fun r : (Angular × X) × X => (r.1.1,r.2)) ((q,p),p) (show ContDiffAt ℝ ∞
      (fun r : (Angular × X) × X => (r.1.1,r.2)) ((q,p),p) by fun_prop)
  exact h.fderiv contDiffAt_snd (by simp)

omit [LocallyCompactSpace X] in
lemma AngleRegular.meas (hf : AngleRegular U f) (he : e ∈ Icc 0 (1/24:ℝ)) (hp : p ∈ U) :
    AEStronglyMeasurable (angleTerm f e p) (volume.restrict (Ioi 0)) := by
  let D := {t : ℝ | e*t ≤ 1}
  have hd : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  let g := fun t : ℝ => (1+t^2)⁻¹ • f (angleData e t) p
  have hc : ContinuousOn g (D ∩ Ioi 0) := by
    intro t ht
    have h := (hf _ (angle_mem he.1 he.2 (le_of_lt ht.2) ht.1) p hp).continuousAt
    have c : Continuous (fun t : ℝ => (angleData e t,p)) :=
      (data_cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
    have k : ContinuousAt (fun t : ℝ => f (angleData e t) p) t := h.comp (f := fun t => (angleData e t,p)) c.continuousAt
    exact ((show ContinuousAt (fun t : ℝ => (1+t^2)⁻¹) t by fun_prop (disch := positivity)).smul k).continuousWithinAt
  have ha := hc.aestronglyMeasurable (μ := volume) (hd.inter measurableSet_Ioi)
  rw [← Measure.restrict_restrict hd] at ha
  exact (aestronglyMeasurable_indicator_iff hd).mpr ha

omit [LocallyCompactSpace X] in
lemma AngleRegular.bound (hf : AngleRegular U f) {K : Set X}
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ e ∈ Icc 0 (1/24:ℝ), ∀ t : ℝ, 0 < t →
      ∀ x ∈ K, ‖angleTerm f e x t‖ ≤ B t := by
  have hc : ContinuousOn (Function.uncurry f) (angleBox ×ˢ K) :=
    fun y hy => (hf _ hy.1 _ (hs hy.2)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (angle_compact.prod hk).exists_bound_of_continuousOn hc
  refine ⟨_, integrable_inv_one_add_sq.mul_const |C|, ?_⟩
  intro e he t ht x hx
  unfold angleTerm
  split_ifs with h
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (1+t^2)⁻¹)]
    exact mul_le_mul_of_nonneg_left ((hC (_,x) ⟨angle_mem he.1 he.2 ht.le h,hx⟩).trans
      (le_abs_self _)) (by positivity)
  · rw [norm_zero]
    positivity

omit [LocallyCompactSpace X] in
lemma AngleRegular.int (hf : AngleRegular U f) (he : e ∈ Icc 0 (1/24:ℝ)) (hp : p ∈ U) :
    IntegrableOn (angleTerm f e p) (Ioi 0) := by
  obtain ⟨B,hB,h⟩ := hf.bound (isCompact_singleton (x := p)) (singleton_subset_iff.mpr hp)
  apply hB.integrableOn.mono' (hf.meas he hp)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact h e he t ht p rfl

theorem AngleRegular.deriv (ho : IsOpen U) (hf : AngleRegular U f) (he : e ∈ Icc 0 (1/24:ℝ)) (hp : p ∈ U) :
    HasFDerivAt (angleAvg f e) (angleAvg (fun q => fderiv ℝ (f q)) e p) p := by
  obtain ⟨K,hk,hpK,hs⟩ := exists_compact_subset ho hp
  obtain ⟨B,hB,h⟩ := hf.diff.bound hk hs
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := angleTerm f e) (F' := angleTerm (fun q => fderiv ℝ (f q)) e)
    (mem_interior_iff_mem_nhds.mp hpK) ?_ (hf.int he hp) (hf.diff.meas he hp) ?_
    hB.integrableOn ?_
  · exact (ho.eventually_mem hp).mono (fun _ hx => hf.meas he hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h e he t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    unfold angleTerm
    by_cases hh : e*t ≤ 1
    · simp only [↓reduceIte, hh]
      have d : ContDiffAt ℝ ∞ (f (angleData e t)) x :=
        (hf _ (angle_mem he.1 he.2 (le_of_lt ht) hh) _ (hs hx)).comp x
          (contDiffAt_const.prodMk contDiffAt_id)
      exact (d.differentiableAt (by simp)).hasFDerivAt.const_smul _
    · simp only [↓reduceIte, hh]
      exact hasFDerivAt_const _ _

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {E : ι → ℝ} {P : ι → X}

theorem AngleRegular.limit (ho : IsOpen U) (hf : AngleRegular U f) (hp : p ∈ U)
    (he : Tendsto E l (𝓝[>] 0)) (hx : Tendsto P l (𝓝 p)) :
    Tendsto (fun i => angleAvg f (E i) (P i)) l (𝓝 (angleAvg f 0 p)) := by
  obtain ⟨K,hk,hpK,hs⟩ := exists_compact_subset ho hp
  obtain ⟨B,hB,h⟩ := hf.bound hk hs
  have he0 := he.mono_right nhdsWithin_le_nhds
  have hu : ∀ᶠ i in l, E i ∈ Icc 0 (1/24:ℝ) :=
    (he.eventually self_mem_nhdsWithin).and
      (he0.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/24))) |>.mono
        fun _ hi => ⟨le_of_lt hi.1,hi.2⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun i => angleTerm f (E i) (P i)) B ?_ ?_ hB.integrableOn ?_
  · filter_upwards [hu,hx.eventually (ho.mem_nhds hp)] with i hi hi'
    exact hf.meas hi hi'
  · filter_upwards [hu,hx.eventually (mem_interior_iff_mem_nhds.mp hpK)] with i hi hi'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h _ hi t ht _ hi'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hm := angle_mem (e := 0) le_rfl (by norm_num) (le_of_lt ht) (by simp)
    have hd : Tendsto (fun i => angleData (E i) t) l (𝓝 (angleData 0 t)) :=
      (data_cont.tendsto (0,t)).comp (he0.prodMk_nhds tendsto_const_nhds)
    have ht' := (hf _ hm _ hp).continuousAt.tendsto.comp (hd.prodMk_nhds hx)
    simp only [angleTerm, zero_mul, zero_le_one, ↓reduceIte]
    apply (ht'.const_smul ((1+t^2)⁻¹)).congr'
    filter_upwards [(he0.mul_const t).eventually (ge_mem_nhds (show 0*t < 1 by simp))] with i hi
    simp [hi, Function.uncurry]


theorem AngleRegular.all_orders (ho : IsOpen U) (hf : AngleRegular U f) (hp : p ∈ U)
    (he : Tendsto E l (𝓝[>] 0)) (hx : Tendsto P l (𝓝 p)) (n : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ n (angleAvg f (E i)) (P i)) l
      (𝓝 (iteratedFDeriv ℝ n (angleAvg f 0) p)) := by
  induction n generalizing F with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ X F).symm.continuous.tendsto _).comp
      (hf.limit ho hp he hx)
  | succ n ih =>
    have eq (u : ℝ) (hu : u ∈ Icc 0 (1/24:ℝ)) (y : X) (hy : y ∈ U) :
        iteratedFDeriv ℝ (n+1) (angleAvg f u) y =
        (continuousMultilinearCurryRightEquiv' ℝ n X F).symm
          (iteratedFDeriv ℝ n (angleAvg (fun q => fderiv ℝ (f q)) u) y) := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      have h : fderiv ℝ (angleAvg f u) =ᶠ[𝓝 y] angleAvg (fun q => fderiv ℝ (f q)) u :=
        (ho.eventually_mem hy).mono fun _ hz => (hf.deriv ho hu hz).fderiv
      rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]
    rw [eq 0 (by simp) p hp]
    apply (((continuousMultilinearCurryRightEquiv' ℝ n X F).symm.continuous.tendsto
      _).comp (ih hf.diff)).congr'
    filter_upwards [he.eventually self_mem_nhdsWithin,
      (he.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds (show (0:ℝ) < 1/24 by norm_num)),
      hx.eventually (ho.mem_nhds hp)] with i hi hu hi'
    exact (eq _ ⟨le_of_lt hi,hu⟩ _ hi').symm
end Dust.Finite
