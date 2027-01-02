import Ring.LabelPatch

open Dust.Finite Dust.RelMotion Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial

variable {s r ε : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {Y : XY → XY} {δ : E → ℝ}

private lemma force_sum {F : Index → E → XY → ℝ}
    (h : ∀ i, LabelPatch hs r x ε Y (F i)) :
    LabelPatch hs r x ε Y (fun y p => ∑ i, F i y p) := by
  simp only [Fin.sum_univ_four]
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

private lemma force_scale {f : E → XY → ℝ} (hf : LabelPatch hs r x ε Y f)
    (hd : ContDiffAt ℝ ∞ δ x) : LabelPatch hs r x ε Y (fun y p => δ y * f y p) := by
  obtain ⟨A,ha,hA⟩ := hf
  refine ⟨_,ha.scale hd,?_⟩
  filter_upwards [hA] with y hy
  intro p hp
  rw [Pi.smul_apply, smul_eq_mul, hy p hp]

private lemma force_half {f : E → XY → ℝ} (hf : LabelPatch hs r x ε Y f) :
    LabelPatch hs r x ε Y (fun y p => f y p / 2) := by
  simpa only [div_eq_inv_mul] using force_scale hf (contDiffAt_const (c := (2:ℝ)⁻¹))

/-- The projected connection force uses only products of the inverse metric,
the first metric derivatives, and the velocity in label coordinates. -/
theorem label_force {U : E → Metric} {I : E → XY → Tensor} {P : E → XY → Space}
    {R b : E → XY → ℝ} {V : E → XY → XY}
    (hr : 4 ≤ r) (hd : ContDiffAt ℝ ∞ δ x)
    (hR : LabelPatch hs r x ε Y R) (hb : LabelPatch hs r x ε Y b)
    (h1 : LabelPatch hs r x ε Y (fun y p => (V y p).1))
    (h2 : LabelPatch hs r x ε Y (fun y p => (V y p).2))
    (hI : ∀ i j, LabelPatch hs r x ε Y (fun y p => I y p i j))
    (hj : ∀ a i j, LabelPatch hs r x ε Y (fun y p => partialD a (fun q => U y q i j) (P y p))) :
    let F := fun y p => RelMotion.force (U y) (I y p) (P y p) ε (δ y) (R y p) (b y p) (V y p)
    LabelPatch hs r x ε Y (fun y p => (F y p).1) ∧
      LabelPatch hs r x ε Y (fun y p => (F y p).2) := by
  let v := fun y p => RelMotion.velocity (δ y) (R y p) (b y p) (V y p)
  let Γ := fun y p => scaledΓ (U y) (I y p) (P y p)
  have hv (i : Index) : LabelPatch hs r x ε Y (fun y p => v y p i) := by
    fin_cases i <;> simp [v, RelMotion.velocity]
    · exact ⟨_, localPatch_one hs (by linarith) x, Eventually.of_forall fun _ _ _ => rfl⟩
    · exact force_scale h1 hd
    · exact (force_scale hR hd).mul hb
    · exact force_scale h2 hd
  have hg (i j k : Index) : LabelPatch hs r x ε Y (fun y p => Γ y p i j k) :=
    force_half (force_sum fun l => (hI i l).mul (((hj j l k).add (hj k l j)).sub (hj l j k)))
  have ha (i : Index) : LabelPatch hs r x ε Y (fun y p => RelMotion.project (Γ y p) (v y p) i) :=
    force_sum fun j => force_sum fun k =>
      (((hg i j k).sub ((hv i).mul (hg 0 j k))).mul (hv j)).mul (hv k)
  have he : ContDiffAt ℝ ∞ (fun _ : E => ε) x := contDiffAt_const
  simp only [RelMotion.force, sq]
  exact ⟨(force_scale (ha 1) he).sub ((force_scale hR he).mul (hb.mul hb)),
    force_scale (ha 3) he⟩

end Dust.Spectral.Spatial
