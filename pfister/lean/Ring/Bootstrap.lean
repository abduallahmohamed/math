import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach

open Filter Set
open scoped ContDiff Topology
noncomputable section
namespace Dust.Bootstrap

/-! The two-space Neumann argument in "Recovering one derivative".
E is the strong space, F the weak space and P the space of parameters.
The multiplier estimates and the weak PDE are separate inputs. -/

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Used only where the perturbation has norm less than one. -/
def solve (A : E →L[ℝ] E) (b : E) : E := Ring.inverse (1 - A) b

variable {A : E →L[ℝ] E} {B : F →L[ℝ] F}

theorem solve_eq (hA : ‖A‖ < 1) (b : E) : (1 - A) (solve A b) = b := by
  exact congrArg (fun T : E →L[ℝ] E => T b)
    (Ring.mul_inverse_cancel _ (Units.oneSub A hA).isUnit)

theorem solve_unique (hA : ‖A‖ < 1) {u b : E} (h : (1 - A) u = b) :
    u = solve A b := by
  rw [← h]
  exact congrArg (fun T : E →L[ℝ] E => T u)
    (Ring.inverse_mul_cancel _ (Units.oneSub A hA).isUnit).symm

theorem solve_agree (j : E →L[ℝ] F) (hA : ‖A‖ < 1) (hB : ‖B‖ < 1)
    (compat : ∀ u, j (A u) = B (j u)) (b : E) :
    j (solve A b) = solve B (j b) := by
  apply solve_unique hB
  simpa only [sub_apply, one_apply_eq_self,
    map_sub, compat] using congrArg j (solve_eq hA b)

theorem lift_unique (j : E →L[ℝ] F) (hA : ‖A‖ < 1) (hB : ‖B‖ < 1)
    (compat : ∀ u, j (A u) = B (j u)) {b : E} {v : F}
    (weak : (1 - B) v = j b) :
    ∃! u : E, (1 - A) u = b ∧ j u = v := by
  exact ⟨solve A b, ⟨solve_eq hA b, (solve_agree j hA hB compat b).trans
    (solve_unique hB weak).symm⟩, fun _ hu => solve_unique hA hu.1⟩

variable {n : ℕ∞ω} {a : P → E →L[ℝ] E} {b : P → E} {s : Set P} {p : P}

theorem solve_contDiffAt (ha : ContDiffAt ℝ n a p) (hb : ContDiffAt ℝ n b p)
    (h : ‖a p‖ < 1) : ContDiffAt ℝ n (fun x => solve (a x) (b x)) p := by
  have hi : ContDiffAt ℝ n Ring.inverse (1 - a p) :=
    contDiffAt_ringInverse ℝ (Units.oneSub (a p) h)
  exact (hi.comp p (contDiffAt_const (c := 1) |>.sub ha)).clm_apply hb

theorem solve_contDiffOn (ha : ContDiffOn ℝ n a s) (hb : ContDiffOn ℝ n b s)
    (h : ∀ x ∈ s, ‖a x‖ < 1) : ContDiffOn ℝ n (fun x => solve (a x) (b x)) s := by
  intro x hx
  have hi : ContDiffAt ℝ n Ring.inverse (1 - a x) :=
    contDiffAt_ringInverse ℝ (Units.oneSub (a x) (h x hx))
  exact (hi.comp_contDiffWithinAt x ((contDiffWithinAt_const (c := 1)).sub
    (ha x hx))).clm_apply (hb x hx)

/-- Smoothing and the gain from Q are expressed as bounded maps with strong
codomain. No parameter smoothness in the weak perturbation B is required. -/
theorem recover {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (j : E →L[ℝ] F) (S : F →L[ℝ] E) (Q : D →L[ℝ] E)
    {c : P → F →L[ℝ] F} {v : P → F} {density comm : P → D}
    (ha : ContDiffOn ℝ n a s) (hv : ContDiffOn ℝ n v s)
    (hd : ContDiffOn ℝ n density s) (hk : ContDiffOn ℝ n comm s)
    (hs : ∀ x ∈ s, ‖a x‖ < 1) (hw : ∀ x ∈ s, ‖c x‖ < 1)
    (compat : ∀ x ∈ s, ∀ u, j (a x u) = c x (j u))
    (weak : ∀ x ∈ s, (1 - c x) (v x) = j (S (v x) + Q (density x + comm x))) :
    ∃ u : P → E, ContDiffOn ℝ n u s ∧ ∀ x ∈ s,
      (1 - a x) (u x) = S (v x) + Q (density x + comm x) ∧ j (u x) = v x := by
  let data := fun x => S (v x) + Q (density x + comm x)
  have hd' : ContDiffOn ℝ n data s :=
    (S.contDiff.comp_contDiffOn hv).add (Q.contDiff.comp_contDiffOn (hd.add hk))
  refine ⟨_, solve_contDiffOn ha hd' hs, ?_⟩
  intro x hx
  exact ⟨solve_eq (hs x hx) _, (solve_agree j (hs x hx) (hw x hx) (compat x hx)
    (data x)).trans (solve_unique (hw x hx) (weak x hx)).symm⟩

def resolve (z : (E →L[ℝ] E) × E) := solve z.1 z.2

/-- Pointwise convergence through first derivatives in the parameters.
The filter may encode thickness tending to zero, with no thickness derivative. -/
theorem resolve_tendsto {I : Type*} {l : Filter I}
    {d : I → P → (E →L[ℝ] E) × E} {d₀ : P → (E →L[ℝ] E) × E}
    (small : ‖(d₀ p).1‖ < 1) (hd₀ : DifferentiableAt ℝ d₀ p)
    (hd : ∀ᶠ i in l, DifferentiableAt ℝ (d i) p)
    (h : Tendsto (fun i => d i p) l (𝓝 (d₀ p)))
    (h' : Tendsto (fun i => fderiv ℝ (d i) p) l (𝓝 (fderiv ℝ d₀ p))) :
    Tendsto (fun i => resolve (d i p)) l (𝓝 (resolve (d₀ p))) ∧
    Tendsto (fun i => fderiv ℝ (resolve ∘ d i) p) l (𝓝 (fderiv ℝ (resolve ∘ d₀) p)) := by
  have smooth : ∀ z : (E →L[ℝ] E) × E, ‖z.1‖ < 1 → ContDiffAt ℝ 1 resolve z :=
    fun _ hz => solve_contDiffAt contDiffAt_fst contDiffAt_snd hz
  have h₀ := smooth (d₀ p) small
  refine ⟨h₀.continuousAt.tendsto.comp h, ?_⟩
  rw [fderiv_comp p (h₀.differentiableAt one_ne_zero) hd₀]
  have comp : Continuous (fun z : (((E →L[ℝ] E) × E) →L[ℝ] E) ×
      (P →L[ℝ] (E →L[ℝ] E) × E) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  have ht := (h₀.continuousAt_fderiv one_ne_zero).tendsto.comp h
  apply ((comp.tendsto _).comp (ht.prodMk_nhds h')).congr'
  filter_upwards [hd, ((continuous_fst.tendsto (d₀ p)).comp h).norm.eventually (gt_mem_nhds small)] with i hi his
  exact (fderiv_comp p ((smooth (d i p) his).differentiableAt one_ne_zero) hi).symm

#print axioms recover
#print axioms resolve_tendsto
end Dust.Bootstrap
