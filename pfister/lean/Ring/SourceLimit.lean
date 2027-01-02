import Ring.SliceEstimate
open Dust.Finite Filter Set Topology
open scoped ContDiff
noncomputable section
namespace Dust.Spectral

variable {ι : Type*} {l : Filter ι} {f : ι → XY × XY → ℝ} {g : XY × XY → ℝ}

structure AllOrders (l : Filter ι) (f : ι → XY × XY → ℝ) (g : XY × XY → ℝ) : Prop where
  finite : ∀ i, DiskSmooth (f i)
  flat : DiskSmooth g
  limit : ∀ m : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ p : XY × XY, p.2 ∈ closedRegion 2 →
    ‖iteratedFDeriv ℝ m (f i) p - iteratedFDeriv ℝ m g p‖ < δ

lemma scaled_error {a b C δ : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ b) (h : a ≤ C*b)
    (h' : b < δ/(C+1)) : a < δ := by
  have k := (lt_div_iff₀ (by positivity : 0 < C+1)).mp h'
  rw [mul_comm,add_mul,one_mul] at k
  exact (h.trans (le_add_of_nonneg_right hb)).trans_lt k

namespace AllOrders
open SliceRegular

theorem step_limit (h : AllOrders l f g) (v : XY) :
    AllOrders l (fun i => step (f i) v) (step g v) := by
  refine ⟨fun i => disk_step (h.finite i) v,disk_step h.flat v,?_⟩
  intro m δ hd
  filter_upwards [h.limit (m+1) (δ/(‖slot v‖+1)) (by positivity)] with i hi
  exact fun p hp => scaled_error (norm_nonneg (slot v)) (norm_nonneg (iteratedFDeriv ℝ (m+1) (f i) p - iteratedFDeriv ℝ (m+1) g p))
    (step_bound (h.finite i) h.flat v m hp) (hi _ hp)

theorem coeff_limit (h : AllOrders l f g) (hf : ∀ i, SliceRegular (f i))
    (hg : SliceRegular g) {y : ι → XY} (hy : ∀ i, y i ∈ sourceOpen)
    {t : ℝ} {n : ℕ} (hn : t ≤ 2*n) :
    Tendsto (fun i => (hf i).lift hn (y i) - hg.lift hn (y i)) l (𝓝 0) := by
  let d := fun i => (hf i).test (y i) - hg.test (y i)
  suffices hc : Tendsto d l (𝓝 0) by
    have hz : bandCoordinate hn 0 = 0 := by simpa using bandCoordinate_sub hn 0 0
    simpa only [Function.comp_def,d,bandCoordinate_sub,hz,lift] using
      ((bandCoordinate_continuous hn).tendsto 0).comp hc
  have eq (i : ι) : ⇑(d i) = pull (f i) (y i) - pull g (y i) := by
    funext x
    change (hf i).test (y i) x - hg.test (y i) x = _
    rw [(hf i).test_eq (hy i),hg.test_eq (hy i)]
    rfl
  apply compact_limit
  · filter_upwards with i
    intro p hp
    rw [eq,Pi.sub_apply,(hf i).off _ p hp,hg.off _ p hp,sub_zero]
  intro m δ hd
  let C := ‖targetMap m‖ * ‖(xy : Plane →L[ℝ] XY)‖ ^ m
  have hc : 0 ≤ C := by unfold C; positivity
  filter_upwards [h.limit m (δ/(C+1)) (by positivity)] with i hi
  intro x
  rw [eq]
  have hb := disk_target_bound (h.finite i) h.flat (hy i) m x
  rw [mul_right_comm] at hb
  apply (scaled_error hc (norm_nonneg _) hb _).le
  apply hi
  change (y i).1^2+(y i).2^2 ≤ (2:ℝ)^2
  norm_num
  exact le_of_lt (hy i)

theorem deriv_limit (h : AllOrders l f g) (hf : ∀ i, SliceRegular (f i))
    (hg : SliceRegular g) {y : ι → XY} (hy : ∀ i, y i ∈ sourceOpen)
    {t : ℝ} {n : ℕ} (ht : 1 < t) (hn : t ≤ 2*n) :
    Tendsto (fun i => fderiv ℝ ((hf i).lift hn) (y i) - fderiv ℝ (hg.lift hn) (y i))
      l (𝓝 0) := by
  have h₁ (v : XY) (L : XY →L[ℝ] ℝ) :
      Tendsto (fun i => row L (((hf i).next v).lift hn (y i)) -
        row L ((hg.next v).lift hn (y i))) l (𝓝 0) := by
    simpa only [Function.comp_def,map_zero,map_sub] using
      ((row L).continuous.tendsto 0).comp
        ((h.step_limit v).coeff_limit (fun i => (hf i).next v) (hg.next v) hy hn)
  have hd := (h₁ (1,0) (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (h₁ (0,1) (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [add_zero] at hd
  apply hd.congr'
  filter_upwards with i
  rw [((hf i).lift_deriv ht hn (hy i)).fderiv,(hg.lift_deriv ht hn (hy i)).fderiv]
  unfold SliceRegular.slope
  abel
end AllOrders

theorem source_orders {a b : ℝ} (hu : a^2+b^2 ≤ 1) {E : ι → ℝ}
    (he : Tendsto E l (𝓝[>] 0)) (hr : ∀ i, E i ∈ Ioc (0:ℝ) (1/24)) :
    AllOrders l (fun i => profile (radialPart (E i) a b)) (profile (flatPart a b)) :=
  ⟨fun i => radialGood a b (hr i),flatGood a b,
    fun n _ hd => he.eventually (masked_orders hu n hd)⟩

theorem source_uniform {a b t : ℝ} {n : ℕ} (hu : a^2+b^2 ≤ 1)
    (ht : 1 < t) (hn : t ≤ 2*n) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ hr : e ∈ Ioc (0:ℝ) (1/24), ∀ y ∈ sourceOpen,
      let F := (regular_profile (radialGood a b hr)).lift hn
      let G := (regular_profile (flatGood a b)).lift hn
      ‖F y - G y‖ < δ ∧ ‖fderiv ℝ F y - fderiv ℝ G y‖ < δ := by
  by_contra! bad
  obtain ⟨e,he,hbad⟩ := exists_seq_forall_of_frequently bad
  choose hr y hy hfar using hbad
  have h := source_orders hu he hr
  let F := fun i => regular_profile (radialGood a b (hr i))
  let G := regular_profile (flatGood a b)
  have hc := (h.coeff_limit F G hy hn).norm
  have hk := (h.deriv_limit F G hy ht hn).norm
  rw [norm_zero] at hc hk
  obtain ⟨i,hi,hj⟩ := ((hc.eventually (gt_mem_nhds hd)).and
    (hk.eventually (gt_mem_nhds hd))).exists
  exact hfar i ⟨hi,hj⟩
end Dust.Spectral
