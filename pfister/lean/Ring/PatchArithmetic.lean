import Ring.LocalProduct

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Dust.Spectral.Spatial.LocalPatch

variable {s r : ℝ} {hs : 3/2 < s} {q : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f g : E → Space → ℝ}

theorem congr (hf : LocalPatch hs q r x f) (h : f =ᶠ[𝓝 x] g) :
    LocalPatch hs q r x g := by
  obtain ⟨A,ha,hA⟩ := hf
  refine ⟨A,ha,?_⟩
  filter_upwards [hA,h] with y hy he
  exact he ▸ hy

theorem add (hf : LocalPatch hs q r x f) (hg : LocalPatch hs q r x g) :
    LocalPatch hs q r x (f+g) := by
  obtain ⟨A,ha,hA⟩ := hf
  obtain ⟨B,hb,hB⟩ := hg
  refine ⟨fun y => A y + B y,ha.add hb,?_⟩
  filter_upwards [hA,hB] with y hy hz
  constructor
  · intro p hp
    simp [hy.1 p hp,hz.1 p hp]
  intro j p hl hu
  simp [hy.2 j p hl hu,hz.2 j p hl hu,rescale,mul_add]

theorem scale (hf : LocalPatch hs q r x f) {c : E → ℝ} (hc : ContDiffAt ℝ ∞ c x) :
    LocalPatch hs q r x (fun y => c y • f y) := by
  obtain ⟨A,ha,hA⟩ := hf
  refine ⟨fun y => c y • A y,hc.smul ha,?_⟩
  filter_upwards [hA] with y hy
  constructor
  · intro p hp
    simp [hy.1 p hp,Complex.real_smul]
  intro j p hl hu
  simp [hy.2 j p hl hu,rescale,Complex.real_smul,mul_left_comm]

theorem neg (hf : LocalPatch hs q r x f) : LocalPatch hs q r x (-f) := by
  apply (hf.scale (contDiffAt_const (c := (-1:ℝ)))).congr
  filter_upwards with y
  simp

theorem sub (hf : LocalPatch hs q r x f) (hg : LocalPatch hs q r x g) :
    LocalPatch hs q r x (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} (I : Finset ι) {F : ι → E → Space → ℝ}
    (h : ∀ i ∈ I, LocalPatch hs q r x (F i)) :
    LocalPatch hs q r x (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards with y
    simp [Patch,OnRing,rescale]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Dust.Spectral.Spatial.LocalPatch
