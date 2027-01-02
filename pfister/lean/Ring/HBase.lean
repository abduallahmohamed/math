import Ring.HVal
import Ring.ChangeJet
import Ring.HReciprocal

noncomputable section
open Filter Topology
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 750000

def hArg (a : ZoomData) (u : Changes) (i j : Index) : HVal :=
  hConst (a.1.2 i j) + a.1.1^2 • hPure ((a.2 (i,j)).1 + (changeJet (u (i,j))).1)

def hGrad (a : ZoomData) (u : Changes) (d i j : Index) : HVal :=
  hPure ((a.2 (i,j)).2.1 d + (changeJet (u (i,j))).2.1 d)

def hHess (a : ZoomData) (u : Changes) (d e i j : Index) : HVal :=
  hPure ((a.2 (i,j)).2.2 d e + (changeJet (u (i,j))).2.2 d e)

variable {a : ZoomData} {u : Changes} {κ : Space → ℝ} {p : Space}
  {ρ δ : ℝ} {H V : Metric} {x : Space}

private theorem h_change_read {z : Coeff} {f : Space → ℝ} (hu : LocalRep 4 z f)
    (hv : ContDiff ℝ 2 f) (x : Space) :
    hRead x (hPure (changeJet z).1) = (f x : ℂ) ∧
    (∀ d, hRead x (hPure ((changeJet z).2.1 d)) = (partialD d f x : ℂ)) ∧
    ∀ d e, hRead x (hPure ((changeJet z).2.2 d e)) =
      (partialD d (partialD e f) x : ℂ) := by
  simp only [hRead_pure]
  exact changeJet_eval hu hv (WithLp.toLp 2 x)

private theorem h_partial_add {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (d : Index) :
    partialD d (fun y => f y + g y) = fun y => partialD d f y + partialD d g y := by
  funext y
  rw [partialD,fderiv_fun_add (hf.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y)]
  rfl

theorem h_base_read (hk : Continuous κ) (hx : κ x = 1)
    (ha : a.1 = frozenData δ H p) (hm : ∀ d, MatchesZoom κ p ρ (slotsOf H d) (a.2 d))
    (hh : ∀ d, ContDiff ℝ 4 (slotsOf H d))
    (hu : ∀ d, LocalRep 4 (u d) (slotsOf V d)) (hv : ∀ d, ContDiff ℝ 2 (slotsOf V d))
    (i j : Index) :
    let G := zoom p ρ H + V
    hRead x (hArg a u i j) = ((δ^2 * G x i j : ℝ) : ℂ) ∧
    (∀ d, hRead x (hGrad a u d i j) = (partialD d (fun y => G y i j) x : ℂ)) ∧
    ∀ d e, hRead x (hHess a u d e i j) =
      (partialD d (partialD e (fun y => G y i j)) x : ℂ) := by
  let f := slotsOf (zoom p ρ H) (i,j)
  let g := slotsOf V (i,j)
  have hf : ContDiff ℝ 2 f := ((hh (i,j)).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).comp
    (g := slotsOf H (i,j)) (f := fun y : Space => p + ρ • y) (by fun_prop)
  have hg : ContDiff ℝ 2 g := hv (i,j)
  have hd (d : Index) : ContDiff ℝ 1 (partialD d f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have he (d : Index) : ContDiff ℝ 1 (partialD d g) :=
    (hg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hp := h_partial_add (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
  obtain ⟨hm₀,hm₁,hm₂⟩ := hm (i,j)
  obtain ⟨hu₀,hu₁,hu₂⟩ := h_change_read (hu (i,j)) hg x
  refine ⟨?_,?_,?_⟩
  · have hr := h_read_rep hm₀ (hk.mul (hf.continuous.sub continuous_const)) x
    change hRead x _ = ((δ^2 * (f x + g x) : ℝ) : ℂ)
    change hRead x _ = ((κ x * (f x - H p i j) : ℝ) : ℂ) at hr
    change hRead x _ = (g x : ℂ) at hu₀
    simp only [hArg,map_add,map_smul,hRead_const,ha,frozenData,hr,hu₀,hx,one_mul,
      Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_sub]
    ring
  · intro d
    have hr := h_read_rep (hm₁ d) (hk.mul (hd d).continuous) x
    change hRead x _ = (partialD d (fun y => f y + g y) x : ℂ)
    rw [hp,hGrad,map_add,map_add,hr,hu₁,hx,one_mul,Complex.ofReal_add]
    rfl
  · intro d e
    have hr := h_read_rep (hm₂ d e) (hk.mul
      (((hd e).continuous_fderiv one_ne_zero).clm_apply continuous_const)) x
    change hRead x _ = (partialD d (partialD e (fun y => f y + g y)) x : ℂ)
    rw [hp,h_partial_add (hd e) (he e),hHess,map_add,map_add,hr,hu₂,hx,one_mul,
      Complex.ofReal_add]
    rfl

private theorem h_local_zero {f : Space → ℝ} (hf : ∀ᶠ y in 𝓝 x, f y = 0)
    (d : Index) : ∀ᶠ y in 𝓝 x, partialD d f y = 0 := by
  filter_upwards [hf.eventually_nhds] with y hy
  have hz : f =ᶠ[𝓝 y] fun _ => 0 := hy
  simp [partialD,hz.fderiv_eq (𝕜 := ℝ)]

theorem h_base_zero (a : ZoomData)
    (hu : ∀ d, LocalRep 4 (u d) (slotsOf V d)) (hv : ∀ d, ContDiff ℝ 2 (slotsOf V d))
    (hz : ∀ᶠ y in 𝓝 x, V y = 0) (i j : Index) :
    hRead x (hArg a u i j) = hRead x (hArg a 0 i j) ∧
    (∀ d, hRead x (hGrad a u d i j) = hRead x (hGrad a 0 d i j)) ∧
    ∀ d e, hRead x (hHess a u d e i j) = hRead x (hHess a 0 d e i j) := by
  have h₀ : ∀ᶠ y in 𝓝 x, slotsOf V (i,j) y = 0 := by
    filter_upwards [hz] with y hy
    simp [slotsOf,hy]
  obtain ⟨hu₀,hu₁,hu₂⟩ := h_change_read (hu (i,j)) (hv (i,j)) x
  refine ⟨?_,?_,?_⟩
  · simp only [hArg,map_add,map_smul,hu₀,h₀.self_of_nhds,Complex.ofReal_zero,Pi.zero_apply,
      map_zero,Prod.fst_zero,add_zero]
  · intro d
    simp only [hGrad,map_add,hu₁,(h_local_zero h₀ d).self_of_nhds,Complex.ofReal_zero,
      Pi.zero_apply,map_zero,Prod.snd_zero,Prod.fst_zero,add_zero]
  · intro d e
    simp only [hHess,map_add,hu₂,(h_local_zero (h_local_zero h₀ e) d).self_of_nhds,
      Complex.ofReal_zero,Pi.zero_apply,map_zero,Prod.snd_zero,add_zero]

end Dust.Spectral.Spatial
