import Ring.HExpr
import Ring.MatterFrame

noncomputable section
open Dust.Finite Dust.RelMotion Matrix Real
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 800000

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {D : P → Space → Prop}
    {δ ε t R₀ J₀ w₀ : ℝ} {V₀ : XY} {F₀ H₀ : Tensor}
    {R J w : P → Space → ℝ} {V : P → Space → XY}
    {F H : P → Space → Tensor}

private def FrameTensor (D : P → Space → Prop) (F : P → Space → Tensor) (F₀ : Tensor) : Prop :=
  ∀ i j, HExpr D (fun p x => F p x i j) (F₀ i j)

private def FrameVec (D : P → Space → Prop) (u : P → Space → Dust.Vec) (u₀ : Dust.Vec) : Prop :=
  ∀ i, HExpr D (fun p x => u p x i) (u₀ i)

private theorem frame_mul (hf : FrameTensor D F F₀) (hh : FrameTensor D H H₀) :
    FrameTensor D (fun p x => F p x * H p x) (F₀ * H₀) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HExpr.sum fun k => (hf i k).mul (hh k j)

private theorem frame_perturb (δ : ℝ) (hh : FrameTensor D H H₀) :
    FrameTensor D (fun p x => perturbed δ (H p x)) (perturbed δ H₀) := by
  intro i j
  exact (HExpr.const D (RelMotion.flat i j)).add ((HExpr.const D (δ^2)).mul (hh i j))

private theorem frame_det (hh : FrameTensor D H H₀) :
    HExpr D (fun p x => (H p x).det) H₀.det := by
  simp only [Matrix.det_apply',Index,Fin.prod_univ_four]
  exact HExpr.sum fun σ => (HExpr.const D ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul
    ((((hh (σ 0) 0).mul (hh (σ 1) 1)).mul (hh (σ 2) 2)).mul (hh (σ 3) 3))

private theorem frame_pair {u v : P → Space → Dust.Vec} {u₀ v₀ : Dust.Vec}
    (hh : FrameTensor D H H₀) (hu : FrameVec D u u₀) (hv : FrameVec D v v₀) :
    HExpr D (fun p x => Dust.pairing (H p x) (u p x) (v p x)) (Dust.pairing H₀ u₀ v₀) := by
  exact HExpr.sum fun i => HExpr.sum fun j => ((hh i j).mul (hu i)).mul (hv j)

private theorem frame_velocity {b : P → Space → ℝ} {b₀ : ℝ}
    (δ : ℝ) (hr : HExpr D R R₀) (hb : HExpr D b b₀)
    (hv : HExpr D (fun p x => (V p x).1) V₀.1) (hz : HExpr D (fun p x => (V p x).2) V₀.2) :
    FrameVec D (fun p x => RelMotion.velocity δ (R p x) (b p x) (V p x)) (RelMotion.velocity δ R₀ b₀ V₀) := by
  intro i
  fin_cases i
  · exact HExpr.const D 1
  · exact (HExpr.const D δ).mul hv
  · exact ((HExpr.const D δ).mul hr).mul hb
  · exact (HExpr.const D δ).mul hz

private theorem frame_clock (L : ℝ) (hc : ClockRegion δ R₀ V₀ H₀)
    (hr : HExpr D R R₀) (hv : HExpr D (fun p x => (V p x).1) V₀.1)
    (hz : HExpr D (fun p x => (V p x).2) V₀.2) (hh : FrameTensor D H H₀) :
    HExpr D (fun p x => gammaAt δ (R p x) L (V p x) (H p x)) (gammaAt δ R₀ L V₀ H₀) ∧
    FrameVec D (fun p x => fourVelocity δ (R p x) L (V p x) (H p x))
      (fourVelocity δ R₀ L V₀ H₀) := by
  have hm : FrameVec D (fun p x => RelMotion.meridian δ (V p x)) (RelMotion.meridian δ V₀) :=
    frame_velocity (V:=V) (V₀:=V₀) δ (HExpr.const D 0) (HExpr.const D 0) hv hz
  have hp : FrameVec D (fun p x => phiVec (R p x)) (phiVec R₀) := by
    intro i
    fin_cases i
    · exact HExpr.const D 0
    · exact HExpr.const D 0
    · exact hr
    · exact HExpr.const D 0
  have hg := frame_perturb δ hh
  have hA := frame_pair hg hm hm
  have hC := frame_pair hg hp hp
  have hD := (HExpr.const D δ).mul (frame_pair hh hm hp)
  have ht := HExpr.const D (δ^2)
  have h₁ := hC.add (HExpr.const D (δ^2 * L^2))
  have h₂ := (ht.mul (hD.pow 2)).sub (hA.mul hC)
  have hd := (clock_den_pos hc.1 hc.2 δ (coeffD δ R₀ V₀ H₀)).ne'
  have hγ := (h₁.div h₂ hd).sqrt (clock_sq_pos hc.1 hc.2 δ L (coeffD δ R₀ V₀ H₀))
  have hn := (clock_pos hc.1 hc.2 δ L (coeffD δ R₀ V₀ H₀)).ne'
  have hb := (((HExpr.const D L).div hγ hn).sub hD).div hC hc.2.ne'
  refine ⟨hγ,?_⟩
  intro i
  exact hγ.mul (frame_velocity (V:=V) (V₀:=V₀) δ hr hb hv hz i)

private theorem frame_density {g : P → Space → ℝ} {g₀ : ℝ}
    (hm : MassRegular H₀ g₀ R₀ ε J₀) (hr : HExpr D R R₀) (hj : HExpr D J J₀)
    (hw : HExpr D w w₀) (hg : HExpr D g g₀) (hh : FrameTensor D H H₀) :
    HExpr D (fun p x => scaledDensity (H p x) (g p x) (R p x) ε (J p x) (w p x))
      (scaledDensity H₀ g₀ R₀ ε J₀ w₀) := by
  have hdet := (frame_det hh).neg.sqrt (neg_pos.mpr hm.det)
  have hden := (((hdet.mul hg).mul hr).mul (HExpr.const D (ε^2))).mul hj
  exact hw.div ((HExpr.const D 2).mul hden) (mul_pos (by norm_num) hm.factor_pos).ne'

private theorem frame_rhs {u : P → Space → Dust.Vec} {u₀ : Dust.Vec}
    (hh : FrameTensor D H H₀) (hu : FrameVec D u u₀) (hw : HExpr D w w₀) (i j : Index) :
    HExpr D (fun p x => matterRhs (H p x) (u p x) (w p x) i j) (matterRhs H₀ u₀ w₀ i j) := by
  have hl (k : Index) : HExpr D (fun p x => Dust.lower (H p x) (u p x) k) (Dust.lower H₀ u₀ k) :=
    HExpr.sum fun l => (hh k l).mul (hu l)
  exact ((HExpr.const D (-16 * Real.pi)).mul hw).mul
    (((hl i).mul (hl j)).add ((hh i j).div (HExpr.const D 2) (by norm_num)))

private theorem frame_times {u : P → Space → Dust.Vec} {u₀ : Dust.Vec}
    (hf : FrameTensor D F F₀) (hu : FrameVec D u u₀) :
    FrameVec D (fun p x => F p x *ᵥ u p x) (F₀ *ᵥ u₀) := by
  intro i
  exact HExpr.sum fun k => (hf i k).mul (hu k)

/-- Smooth local expression for the full source at a regular center. All
positivity and nonvanishing conditions are imposed only at the center. -/
theorem h_frame (hm : MatterRegion δ R₀ ε J₀ V₀ (F₀ᵀ * (H₀ * F₀)))
    (hr : HExpr D R R₀) (hj : HExpr D J J₀) (hw : HExpr D w w₀)
    (hv : HExpr D (fun p x => (V p x).1) V₀.1) (hz : HExpr D (fun p x => (V p x).2) V₀.2)
    (hf : ∀ i j, HExpr D (fun p x => F p x i j) (F₀ i j))
    (hh : ∀ i j, HExpr D (fun p x => H p x i j) (H₀ i j)) (i j : Index) :
    HExpr D (fun p x => frameMatter δ ε t (R p x) (J p x) (w p x) (V p x) (F p x) (H p x) i j)
      (frameMatter δ ε t R₀ J₀ w₀ V₀ F₀ H₀ i j) := by
  have hF : FrameTensor D F F₀ := hf
  have hH : FrameTensor D H H₀ := hh
  have hT : FrameTensor D (fun p x => (F p x)ᵀ) F₀ᵀ := fun k l => hf l k
  have hG := frame_mul hT (frame_mul hH hF)
  obtain ⟨hγ,hu⟩ := frame_clock (V:=V) (√(t/ε)) hm.1 hr hv hz hG
  have hρ := frame_density (hm.regular (√(t/ε))) hr hj hw hγ (frame_perturb δ hG)
  exact frame_rhs (frame_perturb δ hH) (frame_times hF hu) hρ i j

end Dust.Spectral.Spatial
