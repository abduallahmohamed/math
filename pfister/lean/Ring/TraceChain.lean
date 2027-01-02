import Ring.TraceCylinder

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 500000

private theorem meridian_smooth_at (p : Space) (hp : 0 < cylR p) :
    ContDiffAt ℝ ∞ meridianPoint p := by
  have hn : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by intro hz; simp [cylR,hz] at hp
  rw [contDiffAt_pi]
  intro j
  fin_cases j <;> simp [meridianPoint,cylR] <;> fun_prop (disch := exact hn)

variable (χ : Cut {p : Space | 0 < cylR p ∧ radial p < 4})

private theorem cut_meridian_smooth {g : Space → ℝ}
    (hg : ∀ p, 0 < cylR p → ContDiffAt ℝ ∞ g p) :
    ContDiff ℝ ∞ (χ.val * g) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < cylR p
  · exact χ.smooth.contDiffAt.mul (hg p hp)
  have hz : p ∉ tsupport (χ.val * g) :=
    fun h => hp (χ.supp (tsupport_mul_subset_left h)).1
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hz)

theorem trace_smooth {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (χ.val * (f ∘ meridianPoint)) ∧
      HasCompactSupport (χ.val * (f ∘ meridianPoint)) :=
  ⟨cut_meridian_smooth χ fun p hp => hf.contDiffAt.comp p (meridian_smooth_at p hp),
    χ.compact.mul_right⟩

private def chain_cut (i j : Fin 3) : Cut {p : Space | 0 < cylR p ∧ radial p < 4} where
  val := χ.val * (fun p => fderiv ℝ meridianPoint p (spacePart (basis i.succ)) j)
  smooth := by
    apply cut_meridian_smooth
    intro p hp
    have h : ContDiffAt ℝ ∞ (fderiv ℝ meridianPoint) p :=
      (meridian_smooth_at p hp).fderiv_right (by simp)
    exact contDiffAt_pi.mp (h.clm_apply (contDiffAt_const (c := spacePart (basis i.succ)))) j
  compact := χ.compact.mul_right
  supp := tsupport_mul_subset_left.trans χ.supp

theorem trace_chain (i : Fin 3) :
    ∃ c : Fin 3 → Cut {p : Space | 0 < cylR p ∧ radial p < 4}, ∀ f : Space → ℝ, ContDiff ℝ ∞ f →
      partialD i.succ (χ.val * (f ∘ meridianPoint)) =
        (χ.der i).val * (f ∘ meridianPoint) +
          ∑ j : Fin 3, (c j).val * (partialD j.succ f ∘ meridianPoint) := by
  refine ⟨chain_cut χ i,?_⟩
  intro f hf
  funext p
  by_cases hp : 0 < cylR p
  · have hm := (meridian_smooth_at p hp).differentiableAt (by simp)
    have hd := hf.differentiable (by simp)
    have hc := χ.smooth.differentiable (by simp)
    have h := partialD_prod (hc p) ((hd _).comp p hm) i.succ
    change partialD i.succ (χ.val * (f ∘ meridianPoint)) p = _ at h
    rw [h]
    have hchain : partialD i.succ (f ∘ meridianPoint) p =
        ∑ j : Fin 3, fderiv ℝ meridianPoint p (spacePart (basis i.succ)) j *
          partialD j.succ f (meridianPoint p) := by
      unfold partialD
      rw [fderiv_comp _ (hd _) hm,ContinuousLinearMap.comp_apply,direction_spatial]
      rfl
    rw [hchain,add_comm,mul_comm ((f ∘ meridianPoint) p)]
    simp only [Cut.der,Pi.mul_apply,Pi.add_apply,Finset.sum_apply,chain_cut,
      Function.comp_apply,Finset.mul_sum,mul_assoc]
  have hz : partialD i.succ (χ.val * (f ∘ meridianPoint)) p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hp (χ.supp (tsupport_mul_subset_left
        (tsupport_fderiv_apply_subset ℝ (spacePart (basis i.succ)) h))).1
  have hn : p ∉ {p : Space | 0 < cylR p ∧ radial p < 4} := fun h => hp h.1
  simp [hz, (χ.der i).zero (x := p) hn, fun j => (chain_cut χ i j).zero (x := p) hn,
    Finset.sum_apply]

end Dust.Spectral.Spatial

