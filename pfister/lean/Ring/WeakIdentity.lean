import Ring.WeakDisk
open Set Metric Dust.Finite MeasureTheory Filter Topology
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 1200000
variable {r : ℝ}

def localSigned (u : XY → XY) (w : XY → ℝ) (U : XY → Scalar) (z : XY) :=
  diskCutoff z * signedField (trim u) (closedRegion (3/2)) w U (deform (trim u) z)

theorem weak_identity (hr : 1 < r-1) (A : ℝ) {a b : ℝ} (hu : a^2+b^2 ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x : ForceParam,
      ‖x.1‖ < η → ‖x.2‖ < A → ∀ {u : XY → XY} {w : XY → ℝ},
      ShapeRep hr u x.1 → Represents hr x.2 w →
      IsRealRep (weakRing hr A a b e x) (localSigned u w (radialPart e a b)) ∧
      IsRealRep (weakFlat hr A a b x) (localSigned u w (flatPart a b)) := by
  obtain ⟨η,hη,hD⟩ := weakDomain_inside hr A
  obtain ⟨ρ,hρ,hT⟩ := trim_small hr zero_lt_one
  refine ⟨min η ρ,lt_min hη hρ,?_⟩
  let Z := zeroBase hr A
  let F := weakFamily hr A
  filter_upwards [common_fields Z F 3 hu (by norm_num) (motion_spec hr).1
    (cap_nonneg hr A) (base_bound hr A),self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))]
    with e he he0 he1
  intro x hx hw u w h₁ h₂
  have hd : x ∈ thinDomain Z F 3 := interior_subset (hD x (lt_min_iff.mp hx).1 hw)
  obtain ⟨_,_,k,_,h⟩ := hT h₁ (lt_min_iff.mp hx).2 (Subset.rfl : closedRegion (3/2) ⊆ _)
  have hb : ∀ q ∈ closedRegion (3/2), ‖w q‖ ≤ weightCap hr A := by
    intro q hq
    obtain ⟨p,rfl⟩ := xy.surjective q
    have h' := weight_le hr A x (hw.le.trans (le_max_right _ _)) p
    rwa [weight_eq h₂,indicator_of_mem hq] at h'
  have hX : ∀ p, (Z.X + F.V x) p = xy.symm (deform (trim u) (xy p)) := motion_eq h₁
  have hg : ∀ p, (Z.w + F.g x) p = (closedRegion (3/2)).indicator w (xy p) := by
    intro p
    change (0:ℝ) + weightStep hr x p = _
    rw [zero_add,weight_eq h₂]
  have hi := weak_integral h h₂.continuous.measurable (cap_nonneg hr A) hb he0 he1.le hu hX hg
  have hl := log_representative (a := a) (b := b) (Z.hx.add (F.hv x)) (Z.hw.add (F.hg x))
    (by norm_num : (0:ℝ) < 1/2) (add_nonneg (cap_nonneg hr A) (cap_nonneg hr A))
    hd.2.1 hd.2.2
  constructor
  · apply weakCut_rep (F := fun z => signedField (trim u) (closedRegion (3/2)) w
      (radialPart e a b) (deform (trim u) z))
    filter_upwards [(he.2 x hd).1,ae_restrict_mem measurableSet_ball] with p hp hq
    exact hp.trans (hi p hq).1
  · apply weakCut_rep (F := fun z => signedField (trim u) (closedRegion (3/2)) w
      (flatPart a b) (deform (trim u) z))
    filter_upwards [hl,ae_restrict_mem measurableSet_ball] with p hp hq
    exact hp.trans (hi p hq).2
end Dust.Spectral
