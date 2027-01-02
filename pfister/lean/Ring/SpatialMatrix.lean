import Ring.SpaceTest
import Ring.MovePairing

noncomputable section
namespace Dust.Spectral.Spatial
variable {s : ℝ}

def ChartRep (hs : 3/2 < s-1) (u : Vec) (P : Space → Space) : Prop :=
  ∀ p : Domain, 1 + gradientMatrix hs u p =
    (LinearMap.toMatrix' (fderiv ℝ P p.ofLp).toLinearMap).map Complex.ofReal

variable {hs : 3/2 < s-1} {u : Vec} {P : Space → Space}

theorem chart_corr (h : ChartRep hs u P) (i j : Fin 3) (p : Domain) :
    sobolevEmbed hs (correction hs u i j) p =
      (if j = i then 1 else 0) - (chartAdj P p.ofLp j i : ℂ) := by
  rw [correction_eval,h p,Matrix.sub_apply,Matrix.one_apply]
  apply congrArg (fun z : ℂ => (if j = i then 1 else 0) - z)
  exact congrArg (fun M => M j i) (Complex.ofRealHom.map_adjugate
    (LinearMap.toMatrix' (fderiv ℝ P p.ofLp).toLinearMap)).symm

theorem chart_det (h : ChartRep hs u P) (p : Domain) :
    (1 + gradientMatrix hs u p).det = ((fderiv ℝ P p.ofLp).det : ℂ) := by
  rw [h p]
  have he := Complex.ofRealHom.map_det (LinearMap.toMatrix' (fderiv ℝ P p.ofLp).toLinearMap)
  rw [LinearMap.det_toMatrix'] at he
  exact he.symm

end Dust.Spectral.Spatial
