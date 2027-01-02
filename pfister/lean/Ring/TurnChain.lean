import Ring.TraceEnergy
import Ring.TraceChain

noncomputable section
open Filter Topology Dust.Finite Dust.Clock
open scoped ContDiff
namespace Dust.Spectral.Spatial
variable {ε : ℝ} {Y : XY → XY}

private theorem turn_label_at (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (p : Space) (hp : 0 < cylR p) : ContDiffAt ℝ ∞ (tubeLabel ε Y) p := by
  have hn : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by intro hz; simp [cylR,hz] at hp
  have hd : ContDiffAt ℝ ∞ (sectionAt ε) p := by
    unfold sectionAt cylR
    fun_prop (disch := exact hn)
  have eq : tubeLabel ε Y = undo Y ∘ sectionAt ε := funext fun x => (undo_section he hy x).symm
  rw [eq]
  exact hy.inverse.contDiffAt.comp p hd

private theorem turn_cut_smooth (χ : TraceCut) {g : Space → ℝ}
    (hg : ∀ p, 0 < cylR p → ContDiffAt ℝ ∞ g p) : ContDiff ℝ ∞ (χ.val * g) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < cylR p
  · exact χ.smooth.contDiffAt.mul (hg p hp)
  have hz : p ∉ tsupport (χ.val * g) :=
    fun h => hp (χ.supp (tsupport_mul_subset_left h)).1
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hz)

theorem turn_smooth (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (χ : TraceCut) {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (χ.val * (f ∘ tubeLabel ε Y)) ∧ HasCompactSupport (χ.val * (f ∘ tubeLabel ε Y)) :=
  ⟨turn_cut_smooth χ fun p hp => hf.contDiffAt.comp p (turn_label_at he hy p hp),
    χ.compact.mul_right⟩

private def component (j : Fin 2) (v : XY) : ℝ := if j = 0 then v.1 else v.2

private theorem label_direction (f : XY → ℝ) (z v : XY) :
    fderiv ℝ f z v = ∑ j : Fin 2, component j v * labelDir (Finite.xy (Spectral.axes j)) f z := by
  have hv : v = v.1 • ((1,0) : XY) + v.2 • ((0,1) : XY) := by ext <;> simp
  conv_lhs => rw [hv,map_add,map_smul,map_smul]
  simp [Fin.sum_univ_two,component,labelDir,xy_axes.1,xy_axes.2]

private def turn_coeff (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (χ : TraceCut) (i : Fin 3) (j : Fin 2) : TraceCut where
  val := χ.val * (fun p => component j (fderiv ℝ (tubeLabel ε Y) p (spacePart (basis i.succ))))
  smooth := by
    apply turn_cut_smooth
    intro p hp
    have h : ContDiffAt ℝ ∞ (fderiv ℝ (tubeLabel ε Y)) p :=
      (turn_label_at he hy p hp).fderiv_right (by simp)
    have hd := h.clm_apply (contDiffAt_const (c := spacePart (basis i.succ)))
    by_cases hj : j = 0
    · simpa only [component, ite_eq_left hj] using hd.fst
    · simpa only [component, ite_eq_right hj] using hd.snd
  compact := χ.compact.mul_right
  supp := tsupport_mul_subset_left.trans χ.supp

theorem turn_chain (he : ε ∈ Set.Ioc (0:ℝ) (1/24)) (hy : BaselineChart Y)
    (χ : TraceCut) (i : Fin 3) :
    ∃ (d : TraceCut) (c : Fin 2 → TraceCut), ∀ f : XY → ℝ, ContDiff ℝ ∞ f →
      partialD i.succ (χ.val * (f ∘ tubeLabel ε Y)) =
        d.val * (f ∘ tubeLabel ε Y) +
          ∑ j, (c j).val * ((labelDir (Finite.xy (Spectral.axes j)) f) ∘ tubeLabel ε Y) := by
  refine ⟨χ.der i,turn_coeff he hy χ i,?_⟩
  intro f hf
  funext p
  by_cases hp : 0 < cylR p
  · have hm := (turn_label_at he hy p hp).differentiableAt (by simp)
    have hd := hf.differentiable (by simp)
    have hc := χ.smooth.differentiable (by simp)
    have h := partialD_prod (hc p) ((hd _).comp p hm) i.succ
    change partialD i.succ (χ.val * (f ∘ tubeLabel ε Y)) p = _ at h
    rw [h]
    have hchain : partialD i.succ (f ∘ tubeLabel ε Y) p =
        ∑ j : Fin 2, component j (fderiv ℝ (tubeLabel ε Y) p (spacePart (basis i.succ))) *
          labelDir (Finite.xy (Spectral.axes j)) f (tubeLabel ε Y p) := by
      unfold partialD
      rw [fderiv_comp _ (hd _) hm,ContinuousLinearMap.comp_apply,label_direction]
    rw [hchain,add_comm,mul_comm ((f ∘ tubeLabel ε Y) p)]
    simp only [Cut.der,Pi.mul_apply,Pi.add_apply,Finset.sum_apply,turn_coeff,
      Function.comp_apply,Finset.mul_sum,mul_assoc]
  have hz : partialD i.succ (χ.val * (f ∘ tubeLabel ε Y)) p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hp (χ.supp (tsupport_mul_subset_left
        (tsupport_fderiv_apply_subset ℝ (spacePart (basis i.succ)) h))).1
  have hn : p ∉ {p : Space | 0 < cylR p ∧ radial p < 4} := fun h => hp h.1
  simp [hz, (χ.der i).zero (x := p) hn, fun j => (turn_coeff he hy χ i j).zero (x := p) hn]

end Dust.Spectral.Spatial
