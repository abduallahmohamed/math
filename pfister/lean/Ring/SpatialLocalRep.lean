import Ring.SpatialClassical
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s t : ℝ} {x y : Coeff} {f g : Space → ℝ}

def LocalRep (s : ℝ) (x : Coeff) (f : Space → ℝ) :=
  ∃ a : Coeff, represent s x = represent 0 a ∧
    a =ᵐ[volume] fun p : Domain => (f p.ofLp : ℂ)

theorem rep_zero (h : x =ᵐ[volume] fun p : Domain => (f p.ofLp : ℂ)) :
    LocalRep 0 x f := ⟨x,rfl,h⟩

theorem rep_embed (hs : 3/2 < s) (he : ∀ p : Domain, sobolevEmbed hs x p = (f p.ofLp : ℂ)) :
    LocalRep s x f :=
  ⟨lower (by linarith : 0 ≤ s) x,(lower_spec _ _).symm,
    (lower_zero_ae hs x).trans (Eventually.of_forall he)⟩

theorem rep_value (h : LocalRep s x f) (hs : 3/2 < s) (hf : Continuous f) :
    ∀ p : Domain, sobolevEmbed hs x p = (f p.ofLp : ℂ) := by
  obtain ⟨a,he,ha⟩ := h
  have eq : lower (by linarith : 0 ≤ s) x = a :=
    represent_injective 0 ((lower_spec _ _).trans he)
  rw [← eq] at ha
  have hc : Continuous (fun p : Domain => (f p.ofLp : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous)
  exact congrFun ((Continuous.ae_eq_iff_eq volume (sobolevEmbed hs x).continuous hc).mp
    ((lower_zero_ae hs x).symm.trans ha))

theorem rep_lower (h : LocalRep s x f) (ht : t ≤ s) : LocalRep t (lower ht x) f := by
  obtain ⟨a,he,ha⟩ := h
  exact ⟨a,(lower_spec ht x).trans he,ha⟩

theorem rep_add (h : LocalRep s x f) (k : LocalRep s y g) : LocalRep s (x+y) (f+g) := by
  obtain ⟨a,he,ha⟩ := h
  obtain ⟨b,hb,hg⟩ := k
  refine ⟨a+b,by rw [map_add,he,hb,map_add],?_⟩
  filter_upwards [Lp.coeFn_add a b,ha,hg] with p hp h1 h2
  simp only [hp,Pi.add_apply,h1,h2,Complex.ofReal_add]

theorem rep_neg (h : LocalRep s x f) : LocalRep s (-x) (-f) := by
  obtain ⟨a,he,ha⟩ := h
  refine ⟨-a,by rw [map_neg,he,map_neg],?_⟩
  filter_upwards [Lp.coeFn_neg a,ha] with p hp h1
  simp only [hp,Pi.neg_apply,h1,Complex.ofReal_neg]

theorem rep_sum {v : Fin 3 → Coeff} {F : Fin 3 → Space → ℝ}
    (h : ∀ i, LocalRep s (v i) (F i)) : LocalRep s (∑ i, v i) (∑ i, F i) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  exact rep_add (rep_add (h 0) (h 1)) (h 2)

end Dust.Spectral.Spatial
