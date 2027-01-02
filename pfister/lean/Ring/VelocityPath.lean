import Ring.ShiftShape
import Ring.OrderBridge

noncomputable section
open Dust.Finite Filter Topology
namespace Dust.Spectral

variable {a b r : ℝ}

theorem velocity_path (ha : 1 < a) (hr : 1 < r) (n : ℕ) (hl : a+n ≤ r)
    {V : XY → XY} (hv : PlanePair hr V) :
    ∃ A : XY → DiskVector ha, ContDiff ℝ n A ∧
      ∀ p x : XY, x ∈ closedRegion 2 → vectorValue ha (A p) x = V (x+p) := by
  obtain ⟨U,hU,hu⟩ := shift_scalar_orders ha hr n hl hv.1
  obtain ⟨W,hW,hw⟩ := shift_scalar_orders ha hr n hl hv.2
  exact ⟨fun p => (U p,W p),hU.prodMk hW,fun p x hx => Prod.ext (hu p x hx) (hw p x hx)⟩

theorem velocity_paths_global (ha : 1 < a) (hb : 1 < b) (hr : 1 < r)
    (k : ℕ) (hab : a = b+1) (hl : b+2*(k+1) ≤ r) {V : XY → XY} (hv : PlanePair hr V) :
    ∃ (B : XY → DiskVector hb) (A : XY → DiskVector ha),
      ContDiff ℝ (↑(2*k+2:ℕ)) B ∧ ContDiff ℝ (↑(2*k+1:ℕ)) A ∧
      (∀ p, lowerVector ha hb (by linarith) (A p) = B p) ∧
      ∀ p x : XY, x ∈ closedRegion 2 →
        vectorValue hb (B p) x = V (x+p) ∧ vectorValue ha (A p) x = V (x+p) := by
  obtain ⟨B,hB,hb'⟩ := velocity_path hb hr (2*k+2) (by push_cast; linarith) hv
  obtain ⟨A,hA,ha'⟩ := velocity_path ha hr (2*k+1) (by push_cast; linarith) hv
  refine ⟨B,A,hB,hA,?_,fun p x hx => ⟨hb' p x hx,ha' p x hx⟩⟩
  intro p
  apply vectorValue_ext
  intro x hx
  rw [lowerVector_value _ _ _ _ hx,ha' p x hx,hb' p x hx]

theorem velocity_paths (ha : 1 < a) (hb : 1 < b) (hr : 1 < r)
    (k : ℕ) (hab : a = b+1) (hl : b+2*(k+1) ≤ r) {V : XY → XY} (hv : PlanePair hr V) :
    ∃ (B : XY → DiskVector hb) (A : XY → DiskVector ha),
      ContDiffAt ℝ (↑(2*k+2:ℕ)) B 0 ∧ ContDiffAt ℝ (↑(2*k+1:ℕ)) A 0 ∧
      (∀ᶠ p in 𝓝 0, lowerVector ha hb (by linarith) (A p) = B p) ∧
      ∀ᶠ p in 𝓝 0, ∀ x ∈ closedRegion 2,
        vectorValue hb (B p) x = V (x+p) ∧ vectorValue ha (A p) x = V (x+p) := by
  obtain ⟨B,A,hB,hA,hc,he⟩ := velocity_paths_global ha hb hr k hab hl hv
  exact ⟨B,A,hB.contDiffAt,hA.contDiffAt,Eventually.of_forall hc,Eventually.of_forall he⟩

end Dust.Spectral
