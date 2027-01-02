import Ring.GaugeInput
noncomputable section
open Filter Topology Set
namespace Dust.Spectral
set_option maxHeartbeats 1200000

lemma flat_input_inv : ContinuousAt (fun P : fluxCoeff => P.1⁻¹) flatCoeff := by
  have hd : flatCoeff.1.det < 0 := close_det_neg (fun i j => by simp [flatCoeff])
  have he : ContinuousAt Ring.inverse flatCoeff.1.det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun x => Ring.inverse_eq_inv x]
    exact continuousAt_inv₀ hd.ne
  exact (continuousAt_matrix_inv _ he).comp continuousAt_fst

lemma coeff_input_cont (s : ℝ) :
    ContinuousAt (fun p : fluxCoeff × ℝ => inputCoeff p.1 p.2) (flatCoeff,s) := by
  have h : ContinuousAt (fun p : fluxCoeff × ℝ => p.1.1⁻¹) (flatCoeff,s) :=
    flat_input_inv.comp (f:=fun p : fluxCoeff × ℝ => p.1) (x:=(flatCoeff,s)) continuousAt_fst
  refine h.prodMk_nhds ?_
  apply continuousAt_pi.mpr
  intro k
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simp only [Matrix.of_apply]
  have hi (l : Index) : ContinuousAt (fun p : fluxCoeff × ℝ => p.1.1⁻¹ k l) (flatCoeff,s) :=
    continuousAt_pi.mp (continuousAt_pi.mp h k) l
  fun_prop

lemma covector_input_cont : ContinuousAt inputCovector flatCoeff := by
  apply (PiLp.continuous_toLp 2 (fun _ : Index => ℝ)).continuousAt.comp
    (f:=fun P : fluxCoeff => fun j => ∑ a, ∑ l, P.1⁻¹ a l * (P.2 a l j - P.2 j a l / 2))
  apply continuousAt_pi.mpr
  intro j
  have hi (a l : Index) : ContinuousAt (fun P : fluxCoeff => P.1⁻¹ a l) flatCoeff :=
    continuousAt_pi.mp (continuousAt_pi.mp flat_input_inv a) l
  fun_prop

lemma inputCoeff_flat (s : ℝ) : inputCoeff flatCoeff s = flatCoeff := by
  have he : flatCoeff.1 = RelMotion.flat := Matrix.ext fun i j => (RelMotion.flat_eq i j).symm
  apply Prod.ext
  · change flatCoeff.1⁻¹ = flatCoeff.1
    rw [he,flat_inverse]
  · funext k
    ext i j
    simp [inputCoeff,flatCoeff]

def admissibleInputs : Set fluxCoeff :=
  {P | ‖inputCovector P‖ < 1 ∧ ∀ s ∈ Icc (0:ℝ) 1, inputCoeff P s ∈ gaugeNeighborhood}

theorem input_neighborhood : admissibleInputs ∈ 𝓝 flatCoeff := by
  let f := fun p : fluxCoeff × ℝ => inputCoeff p.1 p.2
  have hu : ({flatCoeff} : Set fluxCoeff) ×ˢ Icc (0:ℝ) 1 ⊆ interior (f ⁻¹' gaugeNeighborhood) := by
    rintro ⟨P,s⟩ ⟨hp,_⟩
    change P = flatCoeff at hp
    subst P
    apply mem_interior_iff_mem_nhds.mpr
    apply (coeff_input_cont s).preimage_mem_nhds
    simpa only [inputCoeff_flat] using gauge_neighborhood
  obtain ⟨U,V,hU,_,hk,hp,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior hu
  have hz : inputCovector flatCoeff = 0 := by
    ext b
    simp [inputCovector,flatCoeff]
  have hb : ‖inputCovector flatCoeff‖ < 1 := by simp [hz]
  filter_upwards [hU.mem_nhds (hk (mem_singleton flatCoeff)),
    covector_input_cont.norm.eventually (gt_mem_nhds hb)] with K hK hn
  exact ⟨hn,fun s hs => interior_subset (s:=f ⁻¹' gaugeNeighborhood) (a:=(K,s)) (@h (K,s) ⟨hK,hp hs⟩)⟩

end Dust.Spectral
