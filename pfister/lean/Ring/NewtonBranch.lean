import Ring.ThinBalance
import Ring.NearChart
import Ring.GraphTurnD
noncomputable section
open Dust.Finite Dust.Clock Dust.Spin Filter Topology Set MeasureTheory Metric
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

def turnAccel (X : XY → XY) (x : XY) : XY :=
  (turnD (turnD (fun y => (X y).1)) x, turnD (turnD (fun y => (X y).2)) x)

/-- The two force components of (N) in integral form, with the centering
condition and a valid chart on the mass support. -/
def NewtonBalance (e : ℝ) (u : XY → XY) (t : ℝ) : Prop :=
  (∃ k : NNReal, LocalChart u k (closedRegion (3/2))) ∧
  (∫ x in {x : XY | x.1^2+x.2^2 < 4}, density x * (deform u x).1) = 0 ∧
  ∀ᵐ x ∂volume, x ∈ closedRegion 2 →
    speedSq x • turnAccel (deform u) x + ringField e u x =
      (t / (1+e*(deform u x).1)^3,0)

lemma NewtonBalance.spin_pos {e t : ℝ} {u : XY → XY} (hb : NewtonBalance e u t)
    (he : e ∈ Ioc (0:ℝ) (1/24)) (hc : ContDiff ℝ 2 (fun x => (deform u x).1)) :
    0 < t := by
  obtain ⟨⟨_,hk⟩,_,hf⟩ := hb
  apply Clock.spin hk he.1 he.2 hc
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_mem (measurableSet_closedRegion (3/2))]
    with x hx hs
  have hd : x ∈ closedRegion 2 := by
    change x.1^2+x.2^2 ≤ (3/2:ℝ)^2 at hs
    change x.1^2+x.2^2 ≤ (2:ℝ)^2
    linarith
  rw [← div_eq_mul_inv]
  exact congrArg Prod.fst (hx hd)

theorem newton_near (ha : 1 < a-2) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∃ t ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, thinResidual b hn ⟨e,he⟩ z = 0 →
        NewtonBalance e (vectorValue h (positionPart h z)) z.2 ∧ 0 < z.2 := by
  intro h b
  obtain ⟨s,hs,hb⟩ := thin_balance b hn
  refine ⟨_,inter_mem hs (near_chart ha),?_⟩
  filter_upwards [hb] with e he
  intro hi z hz hz'
  have hw : NewtonBalance e (vectorValue h (positionPart h z)) z.2 := by
    refine ⟨hz.2,thin_center b hn _ z hz',?_⟩
    filter_upwards [he hi z hz.1 hz'] with x hx
    intro hd
    have hg : turnAccel (deform (vectorValue h (positionPart h z))) x =
        vectorValue h z.1.val.2 x - x := graph_turnD ha z.1 x hd
    rw [hg]
    exact hx hd
  exact ⟨hw,hw.spin_pos hi (contDiff_fst.add (disk_c2 ha (positionPart h z).1))⟩

/-- For every sufficiently small positive thickness the equations have a
positive-spin solution inside any prescribed neighborhood of the reference disk. -/
theorem newton_branch (s : ℕ) (hs : 4 ≤ s) :
    let h : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
    ∀ u ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ z ∈ u, NewtonBalance e (vectorValue h (positionPart h z)) z.2 ∧ 0 < z.2 := by
  intro h u hu
  have h4 : (4:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 1 < (s:ℝ)-2 := by linarith
  have hn : (s:ℝ) ≤ 2*s := by linarith
  obtain ⟨t,ht,hb⟩ := newton_near ha hn
  obtain ⟨r,_,hr,hsol⟩ := thin_branch s hs hn (u ∩ t) (inter_mem hu ht)
  filter_upwards [hb,hsol,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))] with e he hf hp hq
  have hi : e ∈ Ioc (0:ℝ) (1/24) := ⟨hp,le_of_lt hq⟩
  obtain ⟨z,hz,hz'⟩ := (hf hi).1.exists
  exact ⟨z,(hr hz).1,he hi z (hr hz).2 hz'⟩

end Dust.Spectral
