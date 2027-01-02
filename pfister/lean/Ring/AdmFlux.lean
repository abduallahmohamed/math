import Ring.SphereThree
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! ADM surface flux in the stationary Cartesian chart, pulled back to the unit sphere. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Pointwise ContDiff
namespace Dust.ADM

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : E) 1
abbrev area : Measure Sphere := (volume : Measure E).toSphere

def normal (θ : Sphere) : Space := θ.val.ofLp

theorem normal_cont : Continuous normal :=
  (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal

theorem coord_cont (i : Fin 3) : Continuous (fun θ => normal θ i) :=
  (continuous_apply i).comp normal_cont

private def act (e : E ≃ₗᵢ[ℝ] E) (θ : Sphere) : Sphere :=
  ⟨e θ.val, by simpa only [Metric.mem_sphere, dist_zero_right, e.norm_map] using θ.property⟩

private theorem invariant (e : E ≃ₗᵢ[ℝ] E) (f : Sphere → ℝ) (hf : Continuous f) :
    (∫ θ, f (act e θ) ∂area) = ∫ θ, f θ ∂area := by
  have hm : Measurable (act e) :=
    (e.continuous.comp continuous_subtypeVal).subtype_mk _ |>.measurable
  have hmap : Measure.map (act e) area = area := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
    congr 1
    have he : Ioo (0:ℝ) 1 • Subtype.val '' (act e ⁻¹' s) =
        e ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' s) := by
      ext y
      rw [Set.mem_smul,mem_preimage,Set.mem_smul]
      constructor
      · rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,rfl⟩
        exact ⟨r,hr,_,⟨act e θ,hθ,rfl⟩,(map_smul e r θ.val).symm⟩
      rintro ⟨r,hr,_,⟨θ,hθ,rfl⟩,hy⟩
      have hh : act e (act e.symm θ) = θ := Subtype.ext (e.apply_symm_apply _)
      refine ⟨r,hr,_,⟨act e.symm θ,show act e (act e.symm θ) ∈ s by rwa [hh],rfl⟩,?_⟩
      apply e.injective
      change e (r • e.symm θ.val) = e y
      rw [map_smul,e.apply_symm_apply,hy]
    rw [he]
    have emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [← emb.map_apply,e.measurePreserving.map_eq]
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,hmap]

def moment (i j : Fin 3) := ∫ θ, normal θ i * normal θ j ∂area

theorem diag_eq (i j : Fin 3) : moment i i = moment j j := by
  have h := invariant (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j))
    (fun θ => normal θ i * normal θ i) ((coord_cont i).mul (coord_cont i))
  simpa [moment,normal,act,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft'_apply] using h.symm

theorem off_diag (i j : Fin 3) (hij : i ≠ j) : moment i j = 0 := by
  let e : Fin 3 → ℝ ≃ₗᵢ[ℝ] ℝ := fun k =>
    if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have h := invariant (LinearIsometryEquiv.piLpCongrRight 2 e)
    (fun θ => normal θ i * normal θ j) ((coord_cont i).mul (coord_cont j))
  have hh : -moment i j = moment i j := by
    simpa [moment,normal,act,LinearIsometryEquiv.piLpCongrRight_apply,e,hij.symm,neg_mul,
      integral_neg] using h
  linarith

theorem normal_sq (θ : Sphere) : ∑ i, normal θ i * normal θ i = 1 := by
  have h := Spectral.radial_unit θ
  rw [← sq_eq_one_iff.mpr (Or.inl h : radial θ.val.ofLp = 1 ∨ radial θ.val.ofLp = -1)]
  unfold radial
  rw [Real.sq_sqrt (by unfold radiusSq; positivity)]
  simp [Fin.sum_univ_three,normal,radiusSq,Dust.xy,sq]

theorem moment_diag (i : Fin 3) : moment i i = 4 * Real.pi / 3 := by
  have h : (∑ j : Fin 3, moment j j) = 4 * Real.pi := by
    unfold moment
    rw [← integral_finsetSum]
    · simp only [normal_sq,integral_const,smul_eq_mul,mul_one]
      exact Spectral.sphere_three
    intro j _
    exact ((coord_cont j).mul (coord_cont j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [fun j => diag_eq j i,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

def component (F : Fields) (i j k l : Fin 3) (r : ℝ) (θ : Sphere) :=
  r^2 * partialD k.succ (fun y => F.g y i.succ j.succ) (r • normal θ) * normal θ l

/-- The surface element on radius r contributes r² in each component.
The two terms are ∂ⱼ gᵢⱼ nᵢ and ∂ᵢ gⱼⱼ nᵢ with spatial indices. -/
def flux (F : Fields) (r : ℝ) :=
  (∑ i : Fin 3, ∑ j : Fin 3, ((∫ θ, component F i j j i r θ ∂area) -
    (∫ θ, component F j j i i r θ ∂area))) / (16 * Real.pi)

theorem component_measurable (F : Fields) (i j k l : Fin 3) (r : ℝ) :
    Measurable (component F i j k l r) := by
  have hp : Continuous (fun θ => r • normal θ) := (continuous_const (y := r)).smul normal_cont
  have hh := (measurable_fderiv_apply_const ℝ (fun y => F.g y i.succ j.succ)
    (spacePart (basis k.succ))).comp hp.measurable
  exact ((measurable_const (a := r^2)).mul hh).mul (coord_cont l).measurable

theorem radial_r {r : ℝ} (hr : 0 < r) (θ : Sphere) : radial (r • normal θ) = r := by
  rw [Spectral.radial_scale,abs_of_pos hr,normal,Spectral.radial_unit,mul_one]

theorem component_limit {F : Fields}
    (i j k l : Fin 3) (a : ℝ)
    (h : Tendsto (fun x => radial x ^ 2 *
      partialD k.succ (fun y => F.g y i.succ j.succ) x + a * (x k / radial x))
      (comap radial atTop) (𝓝 0)) :
    Tendsto (fun r => ∫ θ, component F i j k l r θ ∂area) atTop (𝓝 (-a * moment k l)) := by
  let D := fun x => partialD k.succ (fun y => F.g y i.succ j.succ) x
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, ∀ θ : Sphere,
      |r^2 * D (r • normal θ) + a * normal θ k| < ε := by
    intro ε hε
    have hb := eventually_comap.mp ((Metric.tendsto_nhds.mp h) ε hε)
    filter_upwards [hb,eventually_gt_atTop 0] with r hr hp
    intro θ
    have hh := hr _ (radial_r hp θ)
    rw [dist_zero_right,Real.norm_eq_abs,radial_r hp θ,Pi.smul_apply,smul_eq_mul,
      mul_div_cancel_left₀ _ hp.ne'] at hh
    exact hh
  let b := fun θ => (1 + |a * normal θ k|) * |normal θ l|
  have cb : Continuous b :=
    (continuous_const.add (continuous_const.mul (coord_cont k)).abs).mul (coord_cont l).abs
  unfold moment
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence b
  · exact Eventually.of_forall fun r => (component_measurable F i j k l r).aestronglyMeasurable
  · filter_upwards [he 1 one_pos] with r hr
    refine Eventually.of_forall fun θ => ?_
    rw [Real.norm_eq_abs,component,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have ht := abs_sub (r^2 * D (r • normal θ) + a * normal θ k) (a * normal θ k)
    rw [add_sub_cancel_right] at ht
    exact ht.trans (add_le_add_left (hr θ).le _)
  · exact cb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine Eventually.of_forall fun θ => ?_
  have ht : Tendsto (fun r => r^2 * D (r • normal θ) + a * normal θ k) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε => (he ε hε).mono fun r hr => by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact hr θ
  simpa only [sub_zero,zero_sub,add_sub_cancel_right,← neg_mul,mul_assoc,component,D]
    using (ht.sub_const (a * normal θ k)).mul_const (normal θ l)

theorem flux_limit {F : Fields}
    (A : Tensor) (h : ∀ i j : Index, ∀ k : Fin 3,
      Tendsto (fun x => radial x ^ 2 * partialD k.succ (fun y => F.g y i j) x +
        A i j * (x k / radial x)) (comap radial atTop) (𝓝 0)) :
    Tendsto (flux F) atTop (𝓝 ((∑ i : Fin 3, A i.succ i.succ) / 6)) := by
  let C := fun i j : Fin 3 =>
    -A i.succ j.succ * moment j i - -A j.succ j.succ * moment i i
  have hc : (∑ i : Fin 3, ∑ j : Fin 3, C i j) / (16 * Real.pi) =
      (∑ i : Fin 3, A i.succ i.succ) / 6 := by
    simp only [Fin.sum_univ_three,C,moment_diag,off_diag 0 1 (by decide),off_diag 0 2 (by decide),
      off_diag 1 0 (by decide),off_diag 1 2 (by decide),off_diag 2 0 (by decide),off_diag 2 1 (by decide)]
    field_simp
    ring
  rw [← hc]
  unfold flux
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (component_limit i j j i _ (h _ _ _)).sub (component_limit j j i i _ (h _ _ _))

end Dust.ADM

namespace Dust

theorem Fields.Isolated.adm_flux {F : Fields} (hi : F.Isolated) :
    ∃ A : Tensor, 0 < (∑ i : Fin 3, A i.succ i.succ) / 6 ∧
      (∀ i j, Tendsto (fun x => radial x * (F.g x i j - flat i j)) (comap radial atTop)
        (𝓝 (A i j))) ∧ Tendsto (ADM.flux F) atTop (𝓝 ((∑ i : Fin 3, A i.succ i.succ) / 6)) := by
  obtain ⟨A,hA,h⟩ := hi
  exact ⟨A,hA,fun i j => (h i j).1,ADM.flux_limit A (fun i j => (h i j).2)⟩

theorem Star.adm_positive {F : Fields} {T : Tube} (s : Star F T) :
    ∃ M : ℝ, 0 < M ∧ Tendsto (ADM.flux F) atTop (𝓝 M) := by
  obtain ⟨A,hA,_,h⟩ := s.isolated.adm_flux
  exact ⟨_,hA,h⟩

end Dust
