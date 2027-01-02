import Ring.HVal

noncomputable section
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 950000

section
variable (D : Index → Index → Index → HVal) (I : Index → Index → HVal)

private def qHalf (a : HVal) := (1/2:ℝ) • a

private def qLower (l b c : Index) :=
  qHalf (D b l c + D c l b - D l b c)

private def qGauge (a l b : Index) :=
  D a l b - qHalf (D b a l)

private def qSlope (d a l : Index) :=
  -(∑ i, hMul (I a i) (∑ j, hMul (D d i j) (I j l)))

private def qPair (a l b c : Index) :=
  hMul (qSlope D I a a l) (qLower D l b c) -
  hMul (qSlope D I c a l) (qLower D l b a) -
  qHalf (hMul (qSlope D I b a l) (qGauge D a l c) +
         hMul (qSlope D I c a l) (qGauge D l a b))

private def qGamma (a b c : Index) :=
  ∑ l, hMul (I a l) (qLower D l b c)

private def qContract (j : Index) :=
  ∑ a, ∑ l, hMul (I a l) (qGauge D a l j)

private def qGammaProd (b c : Index) :=
  ∑ a, ∑ l, (hMul (qGamma D I a a l) (qGamma D I l b c) -
    hMul (qGamma D I a c l) (qGamma D I l b a))

private def qGaugeProd (b c : Index) :=
  ∑ k, hMul (qGamma D I k b c) (qContract D I k)

/-- Quadratic part of the reduced Ricci tensor in the unitized H² algebra. -/
def hQuad (i j : Index) : HVal :=
  (∑ a, ∑ l, qPair D I a l i j) + qGammaProd D I i j +
    qHalf (qGaugeProd D I i j + qGaugeProd D I j i)
end

private lemma qHalf_read (x : Space) (a : HVal) : hRead x (qHalf a) = hRead x a / 2 := by
  rw [qHalf,map_smul,Complex.real_smul]
  push_cast
  ring

theorem hQuad_read {x p : Space} {g : Metric} {J : Tensor}
    {D : Index → Index → Index → HVal} {I : Index → Index → HVal}
    (hD : ∀ d i j, hRead x (D d i j) = (partialD d (fun q => g q i j) p : ℂ))
    (hI : ∀ i j, hRead x (I i j) = (J i j : ℂ)) (i j : Index) :
    hRead x (hQuad D I i j) = (quadRic g J i j p : ℂ) := by
  have hl (l b c : Index) : hRead x (qLower D l b c) = (lowerSlot g l b c p : ℂ) := by
    simp [qLower,qHalf_read,hD,lowerSlot,metricD]
  have hg (a l b : Index) : hRead x (qGauge D a l b) = (gaugeSlot g a l b p : ℂ) := by
    simp [qGauge,qHalf_read,hD,gaugeSlot]
  have hs (d a l : Index) : hRead x (qSlope D I d a l) = (invSlope g J d a l p : ℂ) := by
    simp [qSlope,hD,hI,invSlope,Finset.mul_sum]
  have hp (a l : Index) : hRead x (qPair D I a l i j) = (slopePair g J a l i j p : ℂ) := by
    simp [qPair,hs,hl,hg,qHalf_read,slopePair]
  have hΓ (a b c : Index) : hRead x (qGamma D I a b c) = (slotGamma g J a b c p : ℂ) := by
    simp [qGamma,hI,hl,slotGamma]
  have hγ (b : Index) : hRead x (qContract D I b) = (slotGauge g J b p : ℂ) := by
    simp [qContract,hI,hg,slotGauge]
  simp [hQuad,hp,qGammaProd,qGaugeProd,hΓ,hγ,qHalf_read,quadRic,gammaProducts,gaugeProducts]

private abbrev QuadInput := (Index → Index → Index → HVal) × (Index → Index → HVal)

private lemma qMul_smooth {f g : QuadInput → HVal}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => hMul (f z) (g z)) :=
  (hMul.contDiff.comp hf).clm_apply hg

private lemma qHalf_smooth {f : QuadInput → HVal} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => qHalf (f z)) :=
  (contDiff_const (c := (1/2:ℝ))).smul hf

private lemma qSum_smooth {f : Index → QuadInput → HVal}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun z => ∑ i, f i z) :=
  ContDiff.sum (fun i _ => hf i)

theorem hQuad_smooth (i j : Index) :
    ContDiff ℝ ∞ (fun z : (Index → Index → Index → HVal) × (Index → Index → HVal) =>
      hQuad z.1 z.2 i j) := by
  have hd (a b c : Index) : ContDiff ℝ ∞ (fun z : QuadInput => z.1 a b c) := by fun_prop
  have hi (a b : Index) : ContDiff ℝ ∞ (fun z : QuadInput => z.2 a b) := by fun_prop
  have hl (l b c : Index) : ContDiff ℝ ∞ (fun z : QuadInput => qLower z.1 l b c) :=
    qHalf_smooth (((hd b l c).add (hd c l b)).sub (hd l b c))
  have hg (a l b : Index) : ContDiff ℝ ∞ (fun z : QuadInput => qGauge z.1 a l b) :=
    (hd a l b).sub (qHalf_smooth (hd b a l))
  have hs (d a l : Index) : ContDiff ℝ ∞ (fun z : QuadInput => qSlope z.1 z.2 d a l) :=
    (qSum_smooth fun b => qMul_smooth (hi a b)
      (qSum_smooth fun c => qMul_smooth (hd d b c) (hi c l))).neg
  have hp (a l : Index) : ContDiff ℝ ∞ (fun z : QuadInput => qPair z.1 z.2 a l i j) :=
    ((qMul_smooth (hs a a l) (hl l i j)).sub (qMul_smooth (hs j a l) (hl l i a))).sub
      (qHalf_smooth ((qMul_smooth (hs i a l) (hg a l j)).add
        (qMul_smooth (hs j a l) (hg l a i))))
  have hΓ (a b c : Index) : ContDiff ℝ ∞ (fun z : QuadInput => qGamma z.1 z.2 a b c) :=
    qSum_smooth fun l => qMul_smooth (hi a l) (hl l b c)
  have hγ (b : Index) : ContDiff ℝ ∞ (fun z : QuadInput => qContract z.1 z.2 b) :=
    qSum_smooth fun a => qSum_smooth fun l => qMul_smooth (hi a l) (hg a l b)
  have h₁ : ContDiff ℝ ∞ (fun z : QuadInput => qGammaProd z.1 z.2 i j) :=
    qSum_smooth fun a => qSum_smooth fun l =>
      (qMul_smooth (hΓ a a l) (hΓ l i j)).sub (qMul_smooth (hΓ a j l) (hΓ l i a))
  have h₂ (b c : Index) : ContDiff ℝ ∞ (fun z : QuadInput => qGaugeProd z.1 z.2 b c) :=
    qSum_smooth fun k => qMul_smooth (hΓ k b c) (hγ k)
  exact ((qSum_smooth fun a => qSum_smooth (hp a)).add h₁).add
    (qHalf_smooth ((h₂ i j).add (h₂ j i)))

end Dust.Spectral.Spatial
