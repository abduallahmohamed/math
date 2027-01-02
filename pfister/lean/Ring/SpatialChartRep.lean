import Ring.SpatialDeriv
import Ring.SpatialMatrix

namespace Dust.Spectral.Spatial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise agreement of the displacement fields determines the full chart
Jacobian by uniqueness of coordinate derivatives. -/
theorem chart_of_values {s : ℝ} (hs : 3/2 < s-1) (L : SpaceChange E) (w : E) (u : Vec)
    (hu : ∀ i (p : Domain), sobolevEmbed (show 3/2 < s by linarith) (u i) p =
      (L.u w p.ofLp i : ℂ)) : ChartRep hs u (movedPoint L w) := by
  intro p
  ext i j
  let P : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hd := (P.hasFDerivAt.comp p.ofLp
    (((L.smooth w).differentiable one_ne_zero p.ofLp).hasFDerivAt)).hasLineDerivAt
      (Pi.single j 1)
  have he := embed_derivative hs (u i) j p
  have ha : (axes j).ofLp = (Pi.single j 1 : Space) := by
    rw [axes, EuclideanSpace.basisFun_apply]
    rfl
  simp only [hu, WithLp.ofLp_add, WithLp.ofLp_smul, ha] at he
  have hv : sobolevEmbed hs (diff s j (u i)) p =
      (fderiv ℝ (L.u w) p.ofLp (Pi.single j 1) i : ℂ) := he.unique hd
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.map_apply, LinearMap.toMatrix'_apply,
    moved_jac]
  simp [gradientMatrix, hv, Pi.single_apply]
  split <;> simp

end Dust.Spectral.Spatial
