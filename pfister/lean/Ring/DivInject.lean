import Ring.ExtendedBranch

open FourierTransform TemperedDistribution MeasureTheory
namespace Dust.Spectral

/-- A square-integrable fixed point of the smoothing operator vanishes.
The same Fourier datum has Sobolev weights 1 and 1 + ‖p‖², so it vanishes
away from the origin, which has measure zero. -/
private lemma fixed_zero {f : Field} (hf : MemSobolev 0 2 f) (h : smoothPart 1 f = f) :
    f = 0 := by
  obtain ⟨x,hx⟩ := hf
  rw [besselPotential_zero,ContinuousLinearMap.id_apply] at hx
  have h0 : represent 0 x = f := (represented 0 x f).mpr (by
    rw [besselPotential_zero,ContinuousLinearMap.id_apply,hx])
  have h2 : represent 2 x = f := by
    change B (x : Field) = f
    rw [← hx]
    exact h
  obtain ⟨a,ha,he,_⟩ := embed_witness (by norm_num : (1:ℝ) < 2) x
  have hu := (represent_freq_iff 2 x ha).mp he
  have hv := (represent_freq_iff 0 x ha).mp (by rwa [h0,← h2])
  have hn : ∀ᵐ p : Plane ∂volume, p ≠ 0 := by
    rw [ae_iff]
    simp
  have hz : (𝓕 x : Coeff) = 0 := by
    apply Lp.ext
    filter_upwards [hu,hv,hn,Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with p hp hq hn' hz'
    have hw : (weight 2 p - weight 0 p) • a p = 0 := by
      rw [sub_smul,← hp,← hq,sub_self]
    have hw' : weight 2 p - weight 0 p ≠ 0 := by
      norm_num [weight,hn']
    have ha0 := (smul_eq_zero.mp hw).resolve_left hw'
    rw [hz',hq,ha0,smul_zero]
    rfl
  have hx0 : x = 0 := norm_eq_zero.mp (by rw [← Lp.norm_fourier_eq x,hz,norm_zero])
  rw [← h0,hx0,map_zero]

/-- The whole-plane divergence and curl determine a field of nonnegative
Sobolev order uniquely. -/
theorem div_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (lAction s).op := by
  intro x y h
  have hl : Lmap (realize s (x-y)) = 0 := by
    rw [← (lAction s).spec,map_sub,h,sub_self,map_zero]
  have he := Smap_add_Qmap_Lmap 1 (realize s (x-y))
  rw [hl,map_zero,add_zero,Smap_apply] at he
  have hr := (realize_regular s (x-y)).mono hs
  apply sub_eq_zero.mp
  apply realize_injective s
  rw [map_zero]
  exact Prod.ext (fixed_zero hr.1 (congrArg Prod.fst he))
    (fixed_zero hr.2 (congrArg Prod.snd he))

end Dust.Spectral
