import Ring.FieldSections

noncomputable section
open MeasureTheory Real Set
namespace Dust.Finite
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {Y : α → XY} {U V : XY → Scalar} {R ε : ℝ} {f : XY → ℝ}

theorem collect_pair (hU : HasSections μ Y U R) (hV : HasSections μ Y V R)
    (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → f p = 0)
    (A B : XY → Scalar) (c d : XY → ℝ)
    (ha : ∀ i p, sample Y A i p = c p * sample Y U i p)
    (hb : ∀ i p, sample Y B i p = d p * sample Y V i p) :
    (∫ p, gradientPair (fun q => c q * physical μ Y U q)
      (fun q => d q * physical μ Y V q) f p) =
    ∫ p, ∫ i, testPair (A (Y i)) (B (Y i)) (Y i) f p ∂μ := by
  have restrict := restrict_probe (measurableSet_closedRegion R) (fun _ h => h) hz
  rw [restrict _ (by intro p h; simp [gradientPair,h]),
      restrict (fun p => ∫ i, testPair (A (Y i)) (B (Y i)) (Y i) f p ∂μ)
        (by intro p h; simp [testPair,h])]
  apply integral_congr_ae
  filter_upwards [hU.1,hV.1] with p hu hv
  refine (split_pair hu hv f (c p) (d p)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with i
  rw [← ha, ← hb]
  rfl

def WeakPair (R : ℝ) (F G : XY → ℝ) (J : (XY → ℝ) → ℝ) : Prop :=
  ∀ f : XY → ℝ, ContDiff ℝ 1 f → (∀ p, R^2 ≤ p.1^2+p.2^2 → f p = 0) →
    (∫ p, gradientPair F G f p) = J f

def liftRadius (ε : ℝ) (F : XY → ℝ) (p : XY) := (1+ε*p.1)*F p

def equations (R ε : ℝ) (F G : XY → ℝ) (J : (XY → ℝ) → ℝ) : Prop :=
  IntegrableOn F (closedRegion R) ∧ IntegrableOn G (closedRegion R) ∧
  WeakPair R (liftRadius ε F) (liftRadius ε G) J ∧ WeakPair R G (-F) (fun _ => 0)

theorem collect_curl (hU : HasSections μ Y U R) (hV : HasSections μ Y V R)
    (hz : ∀ p, R^2 ≤ p.1^2+p.2^2 → f p = 0) :
    (∫ p, gradientPair (physical μ Y V) (-physical μ Y U) f p) =
    ∫ p, ∫ i, testPair (V (Y i)) (fun x z => -U (Y i) x z) (Y i) f p ∂μ := by
  simpa only [one_mul,neg_mul,Pi.neg_def] using collect_pair hV hU hz V
    (fun y x z => -U y x z) (fun _ => 1) (fun _ => -1)
    (by intros; simp) (by intros; simp [sample])

theorem physical_poisson [IsFiniteMeasure μ]
    (hR : 0 < R) (he : 0 < ε) (hr : ε*R ≤ 1/6)
    (hy : Measurable Y) (hb : ∀ i, Y i ∈ closedRegion R) :
    let J := fun f : XY → ℝ => -(2*π*∫ i, f (Y i) ∂μ)
    equations R ε (physical μ Y (radialPart ε 1 0)) (physical μ Y (radialPart ε 0 1)) J ∧
    equations R 0 (physical μ Y (fun _ => flatX)) (physical μ Y (fun _ => flatZ)) J := by
  have u := ring_sections (μ := μ) hR he hr hy hb (by norm_num : (1:ℝ)^2+0^2 ≤ 1)
  have v := ring_sections (μ := μ) hR he hr hy hb (by norm_num : (0:ℝ)^2+1^2 ≤ 1)
  obtain ⟨x,z⟩ := flat_sections (μ := μ) hR hy hb
  refine ⟨⟨u.2,v.2,?_,?_⟩,⟨x.2,z.2,?_,?_⟩⟩
  · intro g hg hz
    refine (collect_pair u v hz (fun y => weightX ε (1+ε*y.1))
      (fun y => weightZ ε (1+ε*y.1)) (fun p => 1+ε*p.1) (fun p => 1+ε*p.1) ?_ ?_).trans
      (local_poisson hR he hr hy hb hg hz).1
    all_goals intros; simp only [sample,weightX,weightZ,radialPart]; ring
  · intro g hg hz
    exact (collect_curl u v hz).trans (local_poisson hR he hr hy hb hg hz).2.1
  · intro g hg hz
    refine (collect_pair x z hz (fun _ => flatX) (fun _ => flatZ)
      (fun p => 1+0*p.1) (fun p => 1+0*p.1) ?_ ?_).trans
      (local_poisson hR he hr hy hb hg hz).2.2.1
    all_goals intros; simp
  · intro g hg hz
    exact (collect_curl x z hz).trans (local_poisson hR he hr hy hb hg hz).2.2.2
end Dust.Finite
#print axioms Dust.Finite.physical_poisson
