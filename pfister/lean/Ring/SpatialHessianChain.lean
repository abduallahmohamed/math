import Ring.SpatialCanonical

open Filter Topology
namespace Dust.Spectral.Spatial
variable {s : ℝ}

theorem gradient_c1 (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ (b : sourceSpace hs) (i : Fin 3),
      ContDiff ℝ 1 (partialD i.succ (physicalNewton (movingDensity (canonicalChart hs) u b.val.1))) := by
  let L := canonicalChart hs
  filter_upwards [gradientSolve_eq hs, moved_inverse L, moved_regular L] with u hu hi hr
  intro b i
  let P := movedPoint L u
  let F := partialD i.succ (physicalNewton (movingDensity L u b.val.1))
  change ContDiff ℝ 1 F
  have eq : scalar (show 3/2 < s by linarith) (gradientSolve hs (u,b) i) ∘
      Function.invFun P = F := by
    funext y
    simp only [Function.comp_apply, scalar, hu b i, Complex.ofReal_re]
    change F (P (Function.invFun P y)) = F y
    exact congrArg F (Function.rightInverse_invFun hr.1.surjective y)
  rw [← eq]
  exact (scalar_c1 hs _).comp hi

/-- Differentiate the pulled gradient and identify its derivative with the
physical Hessian applied to the chart Jacobian. -/
theorem gradient_chain (hs : 3/2 < s-1) :
    ∀ᶠ u in 𝓝 (0 : Motion hs), ∀ (b : sourceSpace hs) (i j : Fin 3) (p : Domain),
      sobolevEmbed hs (diff s j (gradientSolve hs (u,b) i)) p =
        ∑ k : Fin 3, (partialD k.succ (partialD i.succ
          (physicalNewton (movingDensity (canonicalChart hs) u b.val.1)))
            (movedPoint (canonicalChart hs) u p.ofLp) : ℂ) *
              (1 + gradientMatrix hs u.val p) k j := by
  let L := canonicalChart hs
  filter_upwards [gradientSolve_eq hs, gradient_c1 hs] with u hu hf'
  intro b i j p
  let P := movedPoint L u
  let F := partialD i.succ (physicalNewton (movingDensity L u b.val.1))
  have hp : ContDiff ℝ 1 P := contDiff_id.add (L.smooth u)
  have hf : ContDiff ℝ 1 F := hf' b i
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp p.ofLp
    (((hf.differentiable one_ne_zero (P p.ofLp)).hasFDerivAt).comp p.ofLp
      ((hp.differentiable one_ne_zero p.ofLp).hasFDerivAt))).hasLineDerivAt (Pi.single j 1)
  have he := embed_derivative hs (gradientSolve hs (u,b) i) j p
  have ha : (axes j).ofLp = (Pi.single j 1 : Space) := by
    rw [axes, EuclideanSpace.basisFun_apply]
    rfl
  simp only [hu b i, WithLp.ofLp_add, WithLp.ofLp_smul, ha] at he
  have hv : sobolevEmbed hs (diff s j (gradientSolve hs (u,b) i)) p =
      (fderiv ℝ F (P p.ofLp) (fderiv ℝ P p.ofLp (Pi.single j 1)) : ℂ) := he.unique hd
  have hc : ChartRep hs u.val P := chart_of_values hs L u u.val (fun k q => real_values _ u k q)
  rw [hv, direction_spatial, Complex.ofReal_sum, hc p]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply, Complex.ofReal_mul, mul_comm]
  rfl

end Dust.Spectral.Spatial
