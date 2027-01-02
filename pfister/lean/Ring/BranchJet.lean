import Ring.BranchRhs

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {s r : ℝ} {hs : 3/2 < s-1} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {u : E → Motion hs} {b : E → SourceArray hs r}

theorem branch_jet_global (hu : LocalMotion hs r x u) (hb : ContDiffAt ℝ ∞ b x)
    (a i j : Index) :
    ∃ A : E → Coeff, ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in 𝓝 x, ∀ p : Domain,
      sobolevEmbed (by linarith : 3/2 < s) (A y) p =
        (partialD a (fun q => physicalBranch hs r (u y) (b y) q i j)
          (movedPoint (canonicalChart hs) (u y) p.ofLp) : ℂ) := by
  cases a using Fin.cases with
  | zero =>
    have hz : spacePart (basis 0) = 0 := by ext k; simp [spacePart,basis]
    refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards with y
    intro p
    simp [partialD,hz]
  | succ k =>
    let K := fun y => forgetShells hs r (u y,b y i j)
    have hL : ContDiff ℝ ∞ (forgetShells hs r) := by unfold forgetShells; fun_prop
    have hk : ContDiffAt ℝ ∞ K x :=
      hL.contDiffAt.comp x
        (hu.1.prodMk (contDiffAt_pi.mp (contDiffAt_pi.mp hb i) j))
    have hg : ContDiffAt ℝ ∞ (gradientSolve hs) (K x) := by
      unfold K
      rw [hu.2.1]
      exact gradientSolve_smooth hs (b x i j).val.1
    refine ⟨fun y => gradientSolve hs (K y) k,contDiffAt_pi.mp (hg.comp x hk) k,?_⟩
    have ht : Tendsto u (𝓝 x) (𝓝 0) := hu.2.1 ▸ hu.1.continuousAt.tendsto
    filter_upwards [ht.eventually (gradientSolve_eq hs)] with y hy
    exact hy (b y i j).val.1 k

theorem branch_jet (hu : LocalMotion hs r x u) (hb : ContDiffAt ℝ ∞ b x)
    (a i j : Index) :
    ∃ A : E → Coeff, ContDiffAt ℝ ∞ A x ∧ ∀ᶠ y in 𝓝 x, ∀ p : Domain, radial p.ofLp ≤ 2 →
      sobolevEmbed (by linarith : 3/2 < s) (A y) p =
        (partialD a (fun q => physicalBranch hs r (u y) (b y) q i j)
          (movedPoint (canonicalChart hs) (u y) p.ofLp) : ℂ) := by
  obtain ⟨A,ha,hA⟩ := branch_jet_global hu hb a i j
  exact ⟨A,ha,hA.mono fun _ hy p _ => hy p⟩

end Dust.Spectral.Spatial
