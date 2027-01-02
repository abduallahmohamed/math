import Ring.ShiftBalance
import Ring.LowerInput

noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {a b r : ℝ}
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- Translating the shape and the density uses only their regularity. -/
theorem force_input (ba : 1 < a-1) (k : ℕ) {hr : 1 < r} (hl : a+k ≤ r)
    {U : XY → XY} (hu : PlanePair hr U)
    (u : DiskVector (show 1 < a by linarith))
    (he : EqOn U (vectorValue (show 1 < a by linarith) u) (closedRegion 2)) :
    ∃ Z : XY → DiskInput ba, ContDiff ℝ k Z ∧ diskArgs ba (Z 0) = (u,diskDensity ba) ∧
      (∀ v x : XY, x ∈ closedRegion 2 →
        deform (vectorValue (show 1 < a by linarith) (diskArgs ba (Z v)).1) x =
          deform U (x+v)) ∧
      (∀ v : XY, rad v ≤ 1/2 → ∀ x,
        weightValue ba (diskArgs ba (Z v)).2 x = density (x+v)) := by
  have ha : 1 < a := by linarith
  obtain ⟨V,hV,h0,hv⟩ := shift_shape_orders ha hr k hl hu u he
  let W := fun v => shiftDensity ba (Finite.xy.symm v)
  let Z : XY → DiskInput ba := fun v => (V v,W v)
  have hc : ContDiff ℝ k Z := hV.prodMk (((shiftDensity_smooth ba).of_le
    (show (k : WithTop ℕ∞) ≤ ∞ by simp)).comp Finite.xy.symm.contDiff)
  refine ⟨Z,hc,Prod.ext h0 ?_,hv,?_⟩
  · change W 0 = _
    simp [W]
  intro v h x
  have hh : ‖Finite.xy.symm v‖ ≤ 1/2 := by
    rw [← xy_rad_eq_norm,ContinuousLinearEquiv.apply_symm_apply]
    exact h
  change weightValue ba (W v) x = _
  simpa [W] using shiftDensity_apply ba hh x

/-- Compatible force inputs at consecutive spatial orders, with one extra
translation derivative at the lower order. -/
theorem force_inputs (k : ℕ) (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a) (hab : a = b+1)
    {hr : 1 < r} (hl : b + 2*((k:ℝ)+1) ≤ r)
    {U : XY → XY} (hu : PlanePair hr U)
    (u : DiskVector (show 1 < a by linarith))
    (he : EqOn U (vectorValue (show 1 < a by linarith) u) (closedRegion 2)) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∃ (X : XY → DiskInput bb) (Y : XY → DiskInput ba),
      ContDiff ℝ (↑(2*k+2 : ℕ)) X ∧ ContDiff ℝ (↑(2*k+1 : ℕ)) Y ∧
      diskArgs bb (X 0) = (lowerVector ha hb h u,diskDensity bb) ∧
      diskArgs ba (Y 0) = (u,diskDensity ba) ∧
      lowerInput ba bb h ∘ Y =ᶠ[𝓝 (0:XY)] X ∧
      (∀ v x : XY, x ∈ closedRegion 2 →
        deform (vectorValue hb (diskArgs bb (X v)).1) x = deform U (x+v)) ∧
      (∀ v x : XY, x ∈ closedRegion 2 →
        deform (vectorValue ha (diskArgs ba (Y v)).1) x = deform U (x+v)) ∧
      (∀ v : XY, rad v ≤ 1/2 → ∀ x, weightValue bb (diskArgs bb (X v)).2 x = density (x+v)) ∧
      (∀ v : XY, rad v ≤ 1/2 → ∀ x, weightValue ba (diskArgs ba (Y v)).2 x = density (x+v)) := by
  intro ha hb
  have he' : EqOn U (vectorValue hb (lowerVector ha hb h u)) (closedRegion 2) :=
    fun _ hx => (he hx).trans (lowerVector_value ha hb h u hx).symm
  obtain ⟨X,hX,hX0,hXp,hXw⟩ := force_input bb (2*k+2)
    (by push_cast; linarith : b + ↑(2*k+2 : ℕ) ≤ r) hu _ he'
  obtain ⟨Y,hY,hY0,hYp,hYw⟩ := force_input ba (2*k+1)
    (by push_cast; linarith : a + ↑(2*k+1 : ℕ) ≤ r) hu u he
  refine ⟨X,Y,hX,hY,hX0,hY0,?_,hXp,hYp,hXw,hYw⟩
  have hs : ∀ᶠ v in 𝓝 (0 : XY), rad v ≤ 1/2 :=
    (rad_cont.continuousAt.eventually
      (gt_mem_nhds (show rad (0:XY) < 1/2 by norm_num [rad]))).mono fun _ hv => le_of_lt hv
  exact lower_shift_path ba bb h U Y X (fun v _ => hYp v) (fun v _ => hXp v)
    (hs.mono hYw) (hs.mono hXw)

end Dust.Spectral
