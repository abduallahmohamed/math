import Mathlib.Analysis.Normed.Operator.Banach
import Ring.SymmetricOperator
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.Units
noncomputable section
open Filter Topology
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

def waveWeight (k : ℤ) : ℝ := 1 / (k:ℝ)^2 * 2

lemma weight_sum (S : Finset ℤ) : Summable (fun k : {k // k ∉ S} => waveWeight k.val) :=
  ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_right 2).subtype _

def greenTerm (h : 1 < a) (k : ℤ) : DiskVector h →L[ℝ] DiskVector h :=
  (-(1 / (k:ℝ)^2)) • waveMap h k

lemma term_bound (h : 1 < a) (V : DiskVector h) (k : ℤ) :
    ‖greenTerm h k V‖ ≤ waveWeight k * ‖V‖ := by
  rw [greenTerm,smul_apply,norm_smul,norm_neg,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ)^2),waveWeight,mul_assoc]
  exact mul_le_mul_of_nonneg_left (wave_bound h k V) (by positivity)

lemma green_series (h : 1 < a) (S : Finset ℤ) (V : DiskVector h) :
    Summable (fun k : {k // k ∉ S} => greenTerm h k.val V) :=
  ((weight_sum S).mul_right ‖V‖).of_norm_bounded (fun k => term_bound h V k.val)

def greenLinear (h : 1 < a) (S : Finset ℤ) : DiskVector h →ₗ[ℝ] DiskVector h where
  toFun V := ∑' k : {k // k ∉ S}, greenTerm h k.val V
  map_add' X Y := by
    simp only [map_add]
    exact (green_series h S X).tsum_add (green_series h S Y)
  map_smul' c X := by simp only [map_smul,tsum_const_smul'',RingHom.id_apply]

lemma green_estimate (h : 1 < a) (S : Finset ℤ) (V : DiskVector h) :
    ‖greenLinear h S V‖ ≤ (∑' k : {k // k ∉ S}, waveWeight k.val) * ‖V‖ := by
  have ht := (weight_sum S).mul_right ‖V‖
  have hs : Summable (fun k : {k // k ∉ S} => ‖greenTerm h k.val V‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => term_bound h V k.val) ht
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => term_bound h V k.val) ht)

def diskGreen (h : 1 < a) (S : Finset ℤ) : DiskVector h →L[ℝ] DiskVector h :=
  (greenLinear h S).mkContinuous _ (green_estimate h S)

lemma diskGreen_bound (h : 1 < a) (S : Finset ℤ) :
    ‖diskGreen h S‖ ≤ ∑' k : {k // k ∉ S}, waveWeight k.val :=
  (diskGreen h S).opNorm_le_bound (tsum_nonneg fun _ => by unfold waveWeight; positivity)
    (green_estimate h S)

lemma diskGreen_apply (h : 1 < a) (S : Finset ℤ) (V : DiskVector h) :
    diskGreen h S V = ∑' k : {k // k ∉ S}, greenTerm h k.val V := rfl

theorem diskGreen_small (h : 1 < a) (B : ℝ) (hB : 0 ≤ B) :
    ∃ S : Finset ℤ, 0 ∈ S ∧ (∀ k ∈ S, 2-k ∈ S) ∧ B * ‖diskGreen h S‖ < 1 := by
  have ht := (tendsto_tsum_compl_atTop_zero waveWeight).const_mul B
  rw [mul_zero] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  let U := insert (0 : ℤ) T
  let S := U ∪ U.image (fun k => 2-k)
  refine ⟨S,by simp [S,U],?_,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (diskGreen_bound h S) hB) (hT S ?_)⟩
  · intro k hk
    rcases Finset.mem_union.mp hk with hk|hk
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_union_left _ (by simpa using hj)
  · exact fun k hk => Finset.mem_union_left _ (Finset.mem_insert_of_mem hk)

end Dust.Spectral
