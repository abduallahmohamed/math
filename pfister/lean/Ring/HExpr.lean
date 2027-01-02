import Ring.HSqrt
import Ring.HReciprocal
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def HExpr (D : P → Space → Prop) (f : P → Space → ℝ) (a : ℝ) : Prop :=
  ∃ F : P → HVal, F 0 = hConst a ∧ (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ F p) ∧
    ∀ᶠ p in 𝓝 0, ∀ x, D p x → hRead x (F p) = (f p x : ℂ)

namespace HExpr
variable {D : P → Space → Prop} {f g : P → Space → ℝ} {a b : ℝ}

theorem const (D : P → Space → Prop) (a : ℝ) : HExpr D (fun _ _ => a) a :=
  ⟨fun _ => hConst a,rfl,Eventually.of_forall fun _ => contDiffAt_const,
    Eventually.of_forall fun _ x _ => hRead_const x a⟩

theorem add (hf : HExpr D f a) (hg : HExpr D g b) :
    HExpr D (fun p x => f p x + g p x) (a+b) := by
  obtain ⟨F,hF,dF,eF⟩ := hf
  obtain ⟨G,hG,dG,eG⟩ := hg
  refine ⟨fun p => F p + G p, by simp only [hF,hG,map_add],?_,?_⟩
  · filter_upwards [dF,dG] with p hp hq using hp.add hq
  · filter_upwards [eF,eG] with p hp hq
    intro x hx
    rw [map_add,hp x hx,hq x hx,Complex.ofReal_add]

theorem neg (hf : HExpr D f a) : HExpr D (fun p x => -f p x) (-a) := by
  obtain ⟨F,hF,dF,eF⟩ := hf
  refine ⟨fun p => -F p,by simp only [hF,map_neg],dF.mono fun _ h => h.neg,?_⟩
  filter_upwards [eF] with p hp
  intro x hx
  rw [map_neg,hp x hx,Complex.ofReal_neg]

theorem sub (hf : HExpr D f a) (hg : HExpr D g b) :
    HExpr D (fun p x => f p x - g p x) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : HExpr D f a) (hg : HExpr D g b) :
    HExpr D (fun p x => f p x * g p x) (a*b) := by
  obtain ⟨F,hF,dF,eF⟩ := hf
  obtain ⟨G,hG,dG,eG⟩ := hg
  refine ⟨fun p => hMul (F p) (G p), ?_,?_,?_⟩
  · simp only [hF,hG,hMul_apply]
    change (a*b,a • (0:Coeff) + (b • (0:Coeff) + strongMul (s:=2) (by norm_num) 0 0)) =
      (a*b,(0:Coeff))
    simp
  · filter_upwards [dF,dG] with p hp hq
    exact (hMul.contDiff.contDiffAt.comp p hp).clm_apply hq
  · filter_upwards [eF,eG] with p hp hq
    intro x hx
    rw [hRead_mul,hp x hx,hq x hx,Complex.ofReal_mul]

theorem sqrt (hf : HExpr D f a) (ha : 0 < a) :
    HExpr D (fun p x => Real.sqrt (f p x)) (Real.sqrt a) := by
  obtain ⟨F,hF,dF,eF⟩ := hf
  obtain ⟨R,hR,hr⟩ := h_sqrt_near ha
  have ht : Tendsto F (𝓝 0) (𝓝 (hConst a)) := hF ▸ dF.self_of_nhds.continuousAt.tendsto
  refine ⟨R ∘ F,by rw [Function.comp_apply,hF,hR],?_,?_⟩
  · filter_upwards [dF,ht.eventually hr] with p hp hq using hq.1.comp p hp
  · filter_upwards [eF,ht.eventually hr] with p hp hq
    exact fun x hx => ((hq.2 x).2.2 _ (hp x hx)).2

theorem pow (hf : HExpr D f a) (n : ℕ) :
    HExpr D (fun p x => f p x ^ n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const D 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} [Fintype ι] {f : ι → P → Space → ℝ} {a : ι → ℝ}
    (hf : ∀ i, HExpr D (f i) (a i)) :
    HExpr D (fun p x => ∑ i, f i p x) (∑ i, a i) := by
  unfold HExpr at hf
  choose F hF dF eF using hf
  refine ⟨fun p => ∑ i, F i p,by simp [hF],?_,?_⟩
  · filter_upwards [eventually_all.mpr dF] with p hp using ContDiffAt.sum (fun i _ => hp i)
  · filter_upwards [eventually_all.mpr eF] with p hp
    intro x hx
    simp only [map_sum,Complex.ofReal_sum,fun i => hp i x hx]

theorem inv (hf : HExpr D f a) (ha : a ≠ 0) :
    HExpr D (fun p x => (f p x)⁻¹) a⁻¹ := by
  obtain ⟨F,hF,dF,eF⟩ := hf
  let G := fun p => a⁻¹ • (F p - hConst a)
  have h0 : G 0 = 0 := by simp [G,hF]
  have hd : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ G p :=
    dF.mono fun _ h => (contDiffAt_const (c := a⁻¹)).fun_smul (h.sub (contDiffAt_const (c := hConst a)))
  have ht : Tendsto G (𝓝 0) (𝓝 0) := by simpa only [h0] using hd.self_of_nhds.continuousAt.tendsto
  refine ⟨fun p => a⁻¹ • hRecip (G p),?_,?_,?_⟩
  · have hz : hRecip 0 = hConst 1 := by
      simpa [hRecip] using Dust.Bootstrap.solve_eq
        (by simp : ‖-hMul 0‖ < 1) (hConst 1)
    simp only [h0,hz,← map_smul,smul_eq_mul,mul_one]
  · filter_upwards [hd,ht.eventually h_recip_near] with p hp hq
    exact (contDiffAt_const (c := a⁻¹)).fun_smul (hq.1.comp p hp)
  · filter_upwards [eF,ht.eventually h_recip_near] with p hp hq
    intro x hx
    have h : 1 + hRead x (G p) = (a:ℂ)⁻¹ * (f p x : ℂ) := by
      unfold G
      rw [map_smul,map_sub,hp x hx,hRead_const,Complex.real_smul,
        Complex.ofReal_inv,mul_sub,inv_mul_cancel₀ (by exact_mod_cast ha)]
      ring
    rw [map_smul,hq.2,h,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_inv,
      mul_inv_rev,inv_inv,mul_comm _ (a:ℂ),← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast ha),one_mul]

theorem div (hf : HExpr D f a) (hg : HExpr D g b) (hb : b ≠ 0) :
    HExpr D (fun p x => f p x / g p x) (a/b) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hb)

end HExpr
end Dust.Spectral.Spatial
