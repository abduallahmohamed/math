import Ring.ClockPhysical
noncomputable section
open Dust.Finite Filter Topology
open scoped ContDiff
namespace Dust.RelMotion
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ R L : E → ℝ} {V : E → XY} {H : E → Tensor} {x : E}
set_option maxHeartbeats 1000000

lemma pairing_smooth {X Y : E → Vec}
    (hh : ∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) x)
    (hx : ∀ i, ContDiffAt ℝ ∞ (fun p => X p i) x)
    (hy : ∀ i, ContDiffAt ℝ ∞ (fun p => Y p i) x) :
    ContDiffAt ℝ ∞ (fun p => pairing (H p) (X p) (Y p)) x := by
  unfold pairing
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact ((hh i j).mul (hx i)).mul (hy j)

lemma perturbed_smooth (hd : ContDiffAt ℝ ∞ δ x)
    (hh : ∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) x) (i j : Index) :
    ContDiffAt ℝ ∞ (fun p => perturbed (δ p) (H p) i j) x :=
  contDiffAt_const.add ((hd.pow 2).mul (hh i j))

lemma velocity_smooth {b : E → ℝ} (hd : ContDiffAt ℝ ∞ δ x)
    (hr : ContDiffAt ℝ ∞ R x) (hb : ContDiffAt ℝ ∞ b x) (hv : ContDiffAt ℝ ∞ V x) (i : Index) :
    ContDiffAt ℝ ∞ (fun p => velocity (δ p) (R p) (b p) (V p) i) x := by
  fin_cases i
  · exact contDiffAt_const
  · exact hd.mul hv.fst
  · exact (hd.mul hr).mul hb
  · exact hd.mul hv.snd

theorem coeff_smooth (hd : ContDiffAt ℝ ∞ δ x) (hr : ContDiffAt ℝ ∞ R x)
    (hv : ContDiffAt ℝ ∞ V x) (hh : ∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) x) :
    ContDiffAt ℝ ∞ (fun p => coeffA (δ p) (V p) (H p)) x ∧
    ContDiffAt ℝ ∞ (fun p => coeffC (δ p) (R p) (H p)) x ∧
    ContDiffAt ℝ ∞ (fun p => coeffD (δ p) (R p) (V p) (H p)) x := by
  have hm (i : Index) : ContDiffAt ℝ ∞ (fun p => meridian (δ p) (V p) i) x :=
    velocity_smooth hd (contDiffAt_const (c:=0)) (contDiffAt_const (c:=0)) hv i
  have hp (i : Index) : ContDiffAt ℝ ∞ (fun p => phiVec (R p) i) x := by
    fin_cases i <;> first | exact hr | exact contDiffAt_const
  have hg := perturbed_smooth hd hh
  exact ⟨pairing_smooth hg hm hm,pairing_smooth hg hp hp,hd.mul (pairing_smooth hh hm hp)⟩

theorem clock_regular (hd : ContDiffAt ℝ ∞ δ x) (hr : ContDiffAt ℝ ∞ R x)
    (hl : ContDiffAt ℝ ∞ L x) (hv : ContDiffAt ℝ ∞ V x)
    (hh : ∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) x)
    (hc : ClockRegion (δ x) (R x) (V x) (H x)) :
    ContDiffAt ℝ ∞ (fun p => gammaAt (δ p) (R p) (L p) (V p) (H p)) x ∧
    ContDiffAt ℝ ∞ (fun p => rateAt (δ p) (R p) (L p) (V p) (H p)) x ∧
    ∀ i, ContDiffAt ℝ ∞ (fun p => fourVelocity (δ p) (R p) (L p) (V p) (H p) i) x := by
  obtain ⟨ha,hc',hd'⟩ := coeff_smooth hd hr hv hh
  let D := coeffD (δ x) (R x) (V x) (H x)
  have hn := hc'.add ((hd.pow 2).mul (hl.pow 2))
  have hu := ((hd.pow 2).mul (hd'.pow 2)).sub (ha.mul hc')
  have hg : ContDiffAt ℝ ∞ (fun p => gammaAt (δ p) (R p) (L p) (V p) (H p)) x :=
    (hn.div hu (clock_den_pos hc.1 hc.2 (δ x) D).ne').sqrt
      (clock_sq_pos hc.1 hc.2 (δ x) (L x) D).ne'
  have hb : ContDiffAt ℝ ∞ (fun p => rateAt (δ p) (R p) (L p) (V p) (H p)) x :=
    ((hl.div hg (clock_pos hc.1 hc.2 (δ x) (L x) D).ne').sub hd').div hc' hc.2.ne'
  exact ⟨hg,hb,fun i => hg.mul (velocity_smooth hd hr hb hv i)⟩

theorem clock_region_near (hd : ContDiffAt ℝ ∞ δ x) (hr : ContDiffAt ℝ ∞ R x)
    (hv : ContDiffAt ℝ ∞ V x) (hh : ∀ i j, ContDiffAt ℝ ∞ (fun p => H p i j) x)
    (hz : δ x = 0) (hp : 0 < R x) :
    ∀ᶠ y in 𝓝 x, ClockRegion (δ y) (R y) (V y) (H y) := by
  obtain ⟨ha,hc,_⟩ := coeff_smooth hd hr hv hh
  have h0 : ClockRegion (δ x) (R x) (V x) (H x) := by
    rw [hz]
    exact (clock_initial hp 0 _ _).1
  exact (ha.continuousAt.eventually (gt_mem_nhds h0.1)).and
    (hc.continuousAt.eventually (lt_mem_nhds h0.2))
end Dust.RelMotion
