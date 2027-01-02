import Ring.PatchUniform
import Ring.PatchRoot

open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E}

private theorem choose_sqrt {z : ℂ} {u : ℝ} (hz : ‖z‖ < 1)
    (he : 2*z + z*z = (u : ℂ) - 1) : 1 + z = (Real.sqrt u : ℂ) := by
  have hp : 0 < (1+z).re := by
    have h := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)
    simp only [Complex.add_re,Complex.one_re]
    linarith
  have hsq : (1+z)*(1+z) = (u : ℂ) := by linear_combination he
  have hi := congrArg Complex.im hsq
  simp only [Complex.mul_im,Complex.ofReal_im] at hi
  have hz' : (1+z).im = 0 := by
    apply (mul_eq_zero.mp (show (1+z).re * (1+z).im = 0 by linarith)).resolve_left hp.ne'
  have hr := congrArg Complex.re hsq
  simp only [Complex.mul_re,hz',zero_mul,sub_zero,Complex.ofReal_re] at hr
  have hs : (1+z).re ^ 2 = u := by rw [sq,hr]
  exact Complex.ext (by rw [Complex.ofReal_re,← hs,Real.sqrt_sq hp.le])
    (by rw [hz',Complex.ofReal_im])

private theorem root_patch {a c e b : Pieces} {f : Space → ℝ}
    (ha : Patch hs 0 r a f) (hc : Patch hs 0 r c 1) (he : Patch hs 0 r e 1)
    (hb : ‖sobolevEmbed hs‖ * ‖b‖ < 1)
    (h : (2:ℝ) • b.1 + strongMul hs b.1 b.1 = (a-c).1 ∧
      ∀ j, (2:ℝ) • b.2 j + strongMul hs (b.2 j) (b.2 j) = (a-c).2 j) :
    Patch hs 0 r (e+b) (fun p => Real.sqrt (f p)) := by
  have hn (v : Coeff) (p : Domain) (hv : ‖v‖ ≤ ‖b‖) : ‖sobolevEmbed hs v p‖ < 1 :=
    ((sobolevEmbed hs v).norm_coe_le_norm p).trans_lt
      (((sobolevEmbed hs).le_opNorm v).trans_lt
        ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt hb))
  constructor
  · intro p hp
    have h1 := congrArg (fun z : Coeff => sobolevEmbed hs z p) h.1
    simp only [Prod.fst_sub,map_sub,sub_apply,map_add,add_apply,map_smul,smul_apply,
      Complex.real_smul,Complex.ofReal_ofNat,strongMul_apply,ha.1 p hp,hc.1 p hp,
      Pi.one_apply,Complex.ofReal_one] at h1
    simp only [Prod.fst_add,map_add,add_apply,he.1 p hp,Pi.one_apply,Complex.ofReal_one]
    exact choose_sqrt (hn _ p (norm_fst_le b)) h1
  intro j p hl hu
  have h2 := congrArg (fun z : Coeff => sobolevEmbed hs z p) (h.2 j)
  simp only [Prod.snd_sub,sub_apply,map_sub,map_add,add_apply,map_smul,smul_apply,
    Complex.real_smul,Complex.ofReal_ofNat,strongMul_apply,ha.2 j p hl hu,hc.2 j p hl hu,
    rescale,pow_zero,one_mul,Pi.one_apply,Complex.ofReal_one] at h2
  simp only [Prod.snd_add,add_apply,map_add,he.2 j p hl hu,rescale,pow_zero,one_mul,
    Pi.one_apply,Complex.ofReal_one]
  exact choose_sqrt (hn _ p ((b.2.norm_coe_le_norm j).trans (norm_snd_le b))) h2

/-- Near the constant field one the principal square root is represented
smoothly on the core and on all shells in a common parameter neighborhood. -/
theorem LocalPatch.sqrt_one {f : E → Space → ℝ} (hf : LocalPatch hs 0 r x f)
    (hr : 1 ≤ r) (h0 : ∀ p, f x p = 1) :
    LocalPatch hs 0 r x (fun y p => Real.sqrt (f y p)) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨U,_,hU⟩ := localPatch_one hs hr x
  obtain ⟨R,hz,hd,hR⟩ := piece_root hs
  have hc : Patch hs 0 r (A x) 1 := (show f x = 1 from funext h0) ▸ hA.self_of_nhds
  let D := fun y => A y - A x
  have hD : ContDiffAt ℝ ∞ D x := ha.sub contDiffAt_const
  have hdx : D x = 0 := sub_self _
  have hb : ContDiffAt ℝ ∞ (R ∘ D) x := (show ContDiffAt ℝ ∞ R (D x) by rw [hdx]; exact hd).comp x hD
  have ht : Tendsto D (𝓝 x) (𝓝 0) := hdx ▸ hD.continuousAt
  have hsml : ∀ᶠ y in 𝓝 x, ‖sobolevEmbed hs‖ * ‖(R ∘ D) y‖ < 1 :=
    (continuousAt_const.mul hb.continuousAt.norm).eventually
      (gt_mem_nhds (by simp [hdx,hz]))
  refine ⟨fun y => U x + (R ∘ D) y,contDiffAt_const.add hb,?_⟩
  filter_upwards [hA,hsml,ht.eventually hR] with y hy hl he
  exact root_patch hy hc hU.self_of_nhds hl he

end Dust.Spectral.Spatial
