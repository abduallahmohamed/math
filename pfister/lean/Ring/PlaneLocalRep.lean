import Ring.SourceCoordinate

noncomputable section
open Dust.Finite MeasureTheory
namespace Dust.Spectral

def PlaneRep (s : ℝ) (x : Coeff) (f : XY → ℝ) :=
  ∃ y : Coeff, represent s x = represent 0 y ∧ IsRealRep y f

variable {s : ℝ} {x y : Coeff} {f g : XY → ℝ}

theorem plane_rep_energy (h : PlaneRep 0 x f) :
    ‖x‖^2 = ∫ p, f p ^ 2 := by
  obtain ⟨a,ha,hf⟩ := h
  rw [represent_injective _ ha,← real_inner_self_eq_norm_sq,L2.inner_def,
    ← xy_volume.integral_comp xy.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [hf] with p hp
  rw [real_inner_self_eq_norm_sq,hp,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem plane_compact_coeff (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ x, PlaneRep 0 x f := by
  have hm : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hc
  have h : MemLp (fun p => (f (xy p) : ℂ)) 2 volume :=
    (hm.comp_measurePreserving xy_volume).ofReal
  exact ⟨h.toLp _,h.toLp _,rfl,h.coeFn_toLp⟩

theorem plane_rep_value (hx : PlaneRep s x f) (hs : 1 < s) (hf : Continuous f) :
    Represents hs x f := by
  obtain ⟨a,ha,hf'⟩ := hx
  obtain ⟨b,hb,he⟩ := sobolevEmbed_represents hs x
  rw [← zero_rep] at hb
  have eq := represent_injective 0 (hb.symm.trans ha)
  rw [eq] at he
  have hc : Continuous (fun p => (f (xy p) : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp xy.continuous)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed hs x).continuous hc).mp
    (he.symm.trans hf'))

theorem plane_rep_add (h : PlaneRep s x f) (k : PlaneRep s y g) :
    PlaneRep s (x+y) (f+g) := by
  obtain ⟨a,he,ha⟩ := h
  obtain ⟨b,hb,hg⟩ := k
  refine ⟨a+b,by rw [map_add,he,hb,map_add],?_⟩
  filter_upwards [Lp.coeFn_add a b,ha,hg] with p hp h1 h2
  simp only [hp,Pi.add_apply,h1,h2,Complex.ofReal_add]

theorem plane_rep_sum {ι : Type*} [Fintype ι] {v : ι → Coeff} {F : ι → XY → ℝ}
    (h : ∀ i, PlaneRep s (v i) (F i)) : PlaneRep s (∑ i, v i) (∑ i, F i) := by
  unfold PlaneRep at h
  choose a ha he using h
  refine ⟨∑ i, a i,by simp only [map_sum,ha],?_⟩
  unfold IsRealRep at he
  filter_upwards [Lp.coeFn_finsetSum Finset.univ a,ae_all_iff.mpr he] with p hp ht
  simp only [hp,Finset.sum_apply,Complex.ofReal_sum,ht]

end Dust.Spectral
