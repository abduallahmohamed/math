import Ring.CompactNewton
import Ring.ShellMultiply
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 280000

open Filter Topology
variable {s : ℝ}

abbrev Pieces := Coeff × Shells

def Patch (hs : 3/2 < s) (q : ℕ) (r : ℝ) (z : Pieces) (f : Space → ℝ) : Prop :=
  (∀ p : Domain, radial p.ofLp ≤ 2*r → sobolevEmbed hs z.1 p = (f p.ofLp : ℂ)) ∧
  ∀ j, OnRing hs q (dyad r j) f (z.2 j)

theorem ball_cut {r : ℝ} (hr : 0 < r) : ∃ χ : FullCut,
    (∀ x, radial x ≤ r → χ.val x = 1) ∧ (∀ x, 2*r ≤ radial x → χ.val x = 0) := by
  let A : ContDiffBump (0 : Domain) := ⟨r,2*r,hr,by linarith⟩
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have he (x : Space) : dist (L x) 0 = radial x := by
    rw [dist_zero_right,radial_euclidean]
    rfl
  refine ⟨⟨fun x => A (L x),A.contDiff.comp L.contDiff,
    A.hasCompactSupport.comp_homeomorph L.toHomeomorph,Set.subset_univ _⟩,
    fun x hx => A.one_of_mem_closedBall (Metric.mem_closedBall.mpr ((he x).trans_le hx)),
    fun x hx => A.zero_of_le_dist (hx.trans_eq (he x).symm)⟩

theorem patch_graph (hs : 3/2 < s) {q : ℕ} {r : ℝ} {z : Pieces} {f : Space → ℝ}
    (h : z ∈ shellSpace hs q r)
    (he : ∀ p : Domain, sobolevEmbed hs z.1 p = (f p.ofLp : ℂ)) :
    Patch hs q r z f := by
  refine ⟨fun p _ => he p,?_⟩
  intro j p hl hr
  rw [h j p hl hr,he,WithLp.ofLp_smul,Complex.real_smul,rescale,Complex.ofReal_mul]

theorem patch_product (hs : 3/2 < s) :
    ∃ T : Pieces × Pieces → Pieces, ContDiff ℝ ∞ T ∧ ∀ (q k : ℕ) r x y f g,
      Patch hs q r x f → Patch hs k r y g → Patch hs (q+k) r (T (x,y)) (f*g) := by
  obtain ⟨B,hB⟩ := shell_mul_exists hs
  refine ⟨fun z => (strongMul hs z.1.1 z.2.1,B z.1.2 z.2.2),by fun_prop,?_⟩
  intro q k r x y f g hx hy
  constructor
  · intro p hp
    change sobolevEmbed hs (strongMul hs x.1 y.1) p = _
    rw [strongMul_apply,hx.1 p hp,hy.1 p hp,Pi.mul_apply,Complex.ofReal_mul]
  intro j p hl hr
  change sobolevEmbed hs (B x.2 y.2 j) p = _
  rw [hB,strongMul_apply,hx.2 j p hl hr,hy.2 j p hl hr]
  simp only [rescale,Pi.mul_apply,pow_add,Complex.ofReal_mul]
  ring

end Dust.Spectral.Spatial
