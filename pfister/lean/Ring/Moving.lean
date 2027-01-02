import Ring.Angular

/-! Joint convergence for moving configurations. The parameters may depend on
thickness and vary along any sequence. Their limits must keep the pair apart. -/
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Dust.Finite

theorem force_moving {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {E S X Z A B : ι → ℝ} {s x z a b : ℝ}
    (hE : Tendsto E l (𝓝[>] 0)) (hS : Tendsto S l (𝓝 s))
    (hX : Tendsto X l (𝓝 x)) (hZ : Tendsto Z l (𝓝 z))
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hu : ∀ᶠ i in l, A i ^ 2 + B i ^ 2 ≤ 1) (hd : 0 < x^2 + z^2) :
    Tendsto (fun i => force (E i) (1 + E i*S i) (A i) (B i) (X i) (Z i))
      l (𝓝 ((a*x+b*z)/(x^2+z^2))) := by
  have e := tendsto_nhdsWithin_iff.mp hE
  have rs : Tendsto (fun i => 1 + E i*S i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (e.1.mul hS)
  have rt : Tendsto (fun i => 1 + E i*S i + E i*X i) l (𝓝 1) := by
    simpa using rs.add (e.1.mul hX)
  let d := (x^2+z^2)/2
  have hd' : 0 < d := half_pos hd
  have hm := lt_min hd' zero_lt_one
  let F := fun i t => zoom (E i) (S i) (A i) (B i) (X i) (Z i) t
  rw [← limit_integral hd]
  refine Tendsto.congr' (f₁ := fun i => ∫ t in Ioi (0:ℝ), F i t) ?_ ?_
  · filter_upwards [e.2] with i hi
    exact zoom_integral hi _ _ _ _ _
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := F)
    (major d) ?_ ?_ (major_int _).integrableOn ?_
  · apply Eventually.of_forall
    intro i
    apply Measurable.aestronglyMeasurable
    have hcomp : Measurable (component (E i) (1+E i*S i) (A i) (B i) (X i) (Z i)) := by
      unfold component sep chord
      fun_prop
    exact measurable_const.mul ((hcomp.indicator measurableSet_Ioc).comp
      (measurable_const.mul measurable_id))
  · filter_upwards [e.2, hu, rs.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      rt.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      ((hX.pow 2).add (hZ.pow 2)).eventually (le_mem_nhds (half_lt_self hd))] with i hi hiu hs hr hD
    apply ae_of_all
    intro t
    apply (zoom_bound hi hiu (hd'.trans_le hD) hs hr).trans
    unfold major
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left pi_pos.le hm
      (min_le_min hD le_rfl)) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply (rescale_limit_moving hE hS hX hZ hA hB (tendsto_const_nhds (x := t)) hd).congr'
    filter_upwards [e.2, (e.1.mul_const t).eventually (gt_mem_nhds
      (show 0*t < 1 by simp))] with i hi h
    have hmem : E i*t ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hi ht, h.le⟩
    simp only [F, zoom, indicator_of_mem hmem]

/-- Uniform convergence on any compact family of separated pairs. -/
theorem force_uniform_compact {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {K : Set α} (hK : IsCompact K) {S X Z A B : α → ℝ}
    (hS : ContinuousOn S K) (hX : ContinuousOn X K) (hZ : ContinuousOn Z K)
    (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (hu : ∀ p ∈ K, A p ^ 2 + B p ^ 2 ≤ 1) (hd : ∀ p ∈ K, 0 < X p ^ 2 + Z p ^ 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ K,
      |force ε (1+ε*S p) (A p) (B p) (X p) (Z p) -
        (A p*X p + B p*Z p)/(X p ^ 2 + Z p ^ 2)| < δ := by
  by_contra! bad
  obtain ⟨e, he, hbad⟩ := exists_seq_forall_of_frequently bad
  choose p hp hfar using hbad
  obtain ⟨y,hy,φ,hφ,lim⟩ := hK.tendsto_subseq hp
  have hin : Tendsto (p ∘ φ) atTop (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, Eventually.of_forall (fun n => hp (φ n))⟩
  have c {f : α → ℝ} (hf : ContinuousOn f K) := (hf y hy).tendsto.comp hin
  have h₁ := force_moving (he.comp hφ.tendsto_atTop) (c hS) (c hX) (c hZ) (c hA) (c hB)
    (Eventually.of_forall (fun n => hu _ (hp (φ n)))) (hd _ hy)
  have h₂ := (((c hA).mul (c hX)).add ((c hB).mul (c hZ))).div
    (((c hX).pow 2).add ((c hZ).pow 2)) (hd _ hy).ne'
  have hz := (h₁.sub h₂).abs
  rw [sub_self, abs_zero] at hz
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hδ)).exists
  exact (not_lt_of_ge (hfar (φ n))) hn

end Dust.Finite
#print axioms Dust.Finite.force_moving
#print axioms Dust.Finite.force_uniform_compact
