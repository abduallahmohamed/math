import Ring.BandData

open Dust.Finite Set Filter Topology
open scoped ContDiff SchwartzMap
noncomputable section
namespace Dust.Spectral

theorem radialGood (a b : ℝ) {e : ℝ} (he : e ∈ Ioc (0:ℝ) (1/24)) :
    GoodProfile (radialPart e a b) := fun _ hp => masked_radial a b he.1 he.2 hp

theorem flatGood (a b : ℝ) : GoodProfile (flatPart a b) := fun _ hp => masked_flat a b hp

variable {ι : Type*} {l : Filter ι} {M a b t : ℝ} {n : ℕ}
    {E : ι → ℝ}

theorem band_test_limit (hu : a^2+b^2 ≤ 1) (hM : 0 ≤ M)
    (d : ι → BandData M) (he : Tendsto E l (𝓝[>] 0))
    (hr : ∀ i, E i ∈ Ioc (0:ℝ) (1/24)) :
    Tendsto (fun i => (d i).test (radialGood a b (hr i)) - (d i).test (flatGood a b))
      l (𝓝 0) := by
  apply compact_limit
  · filter_upwards with i
    intro p hp
    change (↑((d i).value (radialPart (E i) a b) (xy p)) : ℂ) -
      ↑((d i).value (flatPart a b) (xy p)) = 0
    simp [(d i).outside _ p hp]
  intro k δ hδ
  let C := ‖(xy : Plane →L[ℝ] XY)‖ ^ k
  have hc : 0 ≤ C := by unfold C; positivity
  have hb := he.eventually (signed_orders hu k hM (show 0 < δ/(C+1) by positivity))
  filter_upwards [hb] with i hi
  intro p
  let f := (d i).value (radialPart (E i) a b)
  let g := (d i).value (flatPart a b)
  have hf : ContDiff ℝ ∞ f := (d i).smooth (radialGood a b (hr i))
  have hg : ContDiff ℝ ∞ g := (d i).smooth (flatGood a b)
  have heq : (⇑((d i).test (radialGood a b (hr i)) - (d i).test (flatGood a b))) =
      fun x : Plane => (↑((f-g) (xy x)) : ℂ) := by
    ext x
    change (↑(f (xy x)) : ℂ) - ↑(g (xy x)) = _
    simp
  rw [heq]
  apply (plane_bound k (f-g) (hf.sub hg) p).trans
  rw [iteratedFDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp)), Pi.sub_apply]
  have h₀ : ‖iteratedFDeriv ℝ k f (xy p) - iteratedFDeriv ℝ k g (xy p)‖ < δ/(C+1) :=
    hi _ _ _ (d i).hy (d i).hs (d i).hm (d i).hi (d i).pos (d i).neg (xy p)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _)).trans ((lt_div_iff₀ (by positivity : 0 < C+1)).mp h₀).le

theorem band_coeff_limit (hu : a^2+b^2 ≤ 1) (hM : 0 ≤ M) (hn : t ≤ 2*n)
    (d : ι → BandData M) (he : Tendsto E l (𝓝[>] 0))
    (hr : ∀ i, E i ∈ Ioc (0:ℝ) (1/24)) :
    Tendsto (fun i => bandCoordinate hn ((d i).test (radialGood a b (hr i))) -
      bandCoordinate hn ((d i).test (flatGood a b))) l (𝓝 0) := by
  have h := ((bandCoordinate_continuous hn).tendsto 0).comp (band_test_limit hu hM d he hr)
  have hz : bandCoordinate hn 0 = 0 := by
    simpa using bandCoordinate_sub hn 0 0
  simpa only [Function.comp_def, bandCoordinate_sub, hz] using h


theorem band_uniform (hu : a^2+b^2 ≤ 1) (hM : 0 ≤ M) (hn : t ≤ 2*n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ hr : e ∈ Ioc (0:ℝ) (1/24), ∀ d : BandData M,
      ‖bandCoordinate hn (d.test (radialGood a b hr)) -
        bandCoordinate hn (d.test (flatGood a b))‖ < δ := by
  by_contra! bad
  obtain ⟨e,he,hbad⟩ := exists_seq_forall_of_frequently bad
  choose hr d hd using hbad
  have h := (band_coeff_limit hu hM hn d he hr).norm
  rw [norm_zero] at h
  obtain ⟨i,hi⟩ := (h.eventually (gt_mem_nhds hδ)).exists
  exact (not_lt_of_ge (hd i)) hi

end Dust.Spectral
