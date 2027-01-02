import Ring.LapGain
import Ring.LapTurnComm
import Ring.ShiftShape
noncomputable section
open MeasureTheory Dust.Finite TemperedDistribution LineDeriv Laplacian
namespace Dust.Spectral
variable {s t : ℝ} {f : XY → ℝ} {x y : Coeff}
set_option maxHeartbeats 950000

lemma plane_realize {h : 1 < s} (hf : PlaneValue h f) :
    ∃ x, Represents h x f := by
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,fun p => by simpa using hx (Finite.xy p)⟩

lemma Represents.plane {h : 1 < s} (hx : Represents h x f) : PlaneValue h f :=
  ⟨x,fun p => by simpa using hx (Finite.xy.symm p)⟩

lemma Represents.raise {hs : 1 < s} (ht : 1 < t)
    (hx : Represents hs x f) (he : represent t y = represent s x) : Represents ht y f := by
  obtain ⟨v,hv,ha⟩ := sobolevEmbed_represents hs x
  have hh := Measure.eq_of_ae_eq ((sobolevEmbed_ae ht y v (he.trans hv)).symm.trans ha)
    (sobolevEmbed ht y).continuous (sobolevEmbed hs x).continuous
  intro p
  exact (congrFun hh p).trans (hx p)

lemma Represents.field_eq {hs : 1 < s} {ht : 1 < t}
    (hx : Represents hs x f) (hy : Represents ht y f) : represent s x = represent t y := by
  ext φ
  apply Complex.ext
  · exact (hx.test Complex.reCLM φ).trans (hy.test Complex.reCLM φ).symm
  · exact (hx.test Complex.imCLM φ).trans (hy.test Complex.imCLM φ).symm

lemma Represents.label_dir {hs : 1 < s} (ht : 1 < s-1) (hx : Represents hs x f)
    (hf : Differentiable ℝ f) (i : Fin 2) :
    Represents ht (partialOp s i x) (labelDir (Finite.xy (axes i)) f) := by
  intro p
  have hl : HasDerivAt (fun t : ℝ => Finite.xy (p+t • axes i)) (Finite.xy (axes i)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (Finite.xy (axes i))).const_add (Finite.xy p))
  have hd := (show HasFDerivAt f (fderiv ℝ f (Finite.xy p)) (Finite.xy (p+(0:ℝ) • axes i)) by
    simpa using (hf _).hasFDerivAt).comp_hasDerivAt (0:ℝ) hl
  have hh := embed_derivative ht x i p
  have hx' : ∀ q, sobolevEmbed (show 1 < s by linarith) x q = (f (Finite.xy q) : ℂ) := hx
  simp_rw [hx'] at hh
  exact hh.unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd)

theorem Represents.label_lap {hs : 1 < s} (ht : 1 < s-1-1) (hx : Represents hs x f)
    (hf : ContDiff ℝ 2 f) :
    ∃ y, Represents ht y (labelLap f) ∧ represent (s-1-1) y = Δ (represent s x) := by
  let H := fun i => partialOp (s-1) i (partialOp s i x)
  have he (i : Fin 2) : Represents ht (H i)
      (labelDir (Finite.xy (axes i)) (labelDir (Finite.xy (axes i)) f)) :=
    (hx.label_dir (by linarith) (hf.differentiable (by norm_num)) i).label_dir ht
      ((labelDir_diff (n:=1) _ hf).differentiable (by norm_num)) i
  refine ⟨H 0 + H 1,?_,?_⟩
  · intro p
    rw [map_add,add_apply,he 0 p,he 1 p,xy_axes.1,xy_axes.2,
      labelLap,Complex.ofReal_add]
  · unfold H partialOp
    rw [map_add,laplacian_eq_sum axes,Fin.sum_univ_two,
      (partial_exists (s-1) (axes 0)).choose_spec,(partial_exists (s-1) (axes 1)).choose_spec,
      (partial_exists s (axes 0)).choose_spec,(partial_exists s (axes 1)).choose_spec]
end Dust.Spectral
