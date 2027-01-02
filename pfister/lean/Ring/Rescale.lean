import Ring.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Rescale the azimuth at the collapsing length scale. The apparent singularity
at zero thickness cancels before taking the one-sided limit. -/
open Real Filter
open scoped Topology
noncomputable section
namespace Dust.Finite

def scaledChord (ε t : ℝ) : ℝ := (π / 2 * t * sinc (π / 2 * (ε*t)))^2

theorem chord_rescale (ε t : ℝ) : chord (ε*t) = ε^2 * scaledChord ε t := by
  have h : ∀ v : ℝ, sin v = v * sinc v := by
    intro v
    by_cases e : v = 0
    · simp [e]
    · rw [sinc_of_ne_zero e, mul_div_cancel₀ _ e]
  unfold chord scaledChord
  rw [h]
  ring

def scaledSep (ε s x z t : ℝ) : ℝ :=
  x^2 + z^2 + 4 * (1 + ε*s) * (1 + ε*s + ε*x) * scaledChord ε t

theorem sep_rescale (ε s x z t : ℝ) :
    sep ε (1+ε*s) x z (ε*t) = ε^2 * scaledSep ε s x z t := by
  unfold sep scaledSep
  rw [chord_rescale]
  ring

def scaledNumerator (ε s a b x z t : ℝ) :=
  π * (a * (x + 2*(1+ε*s)*ε*scaledChord ε t) + b*z)

theorem component_rescale {ε : ℝ} (he : 0 < ε) (s a b x z t : ℝ) :
    ε * component ε (1+ε*s) a b x z (ε*t) =
      scaledNumerator ε s a b x z t / (scaledSep ε s x z t * √(scaledSep ε s x z t)) := by
  unfold component
  rw [sep_rescale, chord_rescale, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq he.le,
    ← mul_div_assoc]
  rw [← mul_div_mul_left (scaledNumerator ε s a b x z t) _ (pow_ne_zero 3 he.ne')]
  congr 1
  · unfold scaledNumerator
    ring
  · ring


/-- Joint convergence allows the two source coordinates and the azimuth
parameter to move as thickness shrinks, provided the limiting pair is distinct. -/
theorem rescale_limit_moving {ι : Type*} {l : Filter ι}
    {E S X Z A B T : ι → ℝ} {s x z a b t : ℝ}
    (hE : Tendsto E l (𝓝[>] 0)) (hS : Tendsto S l (𝓝 s))
    (hX : Tendsto X l (𝓝 x)) (hZ : Tendsto Z l (𝓝 z))
    (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b))
    (hT : Tendsto T l (𝓝 t)) (hd : 0 < x^2 + z^2) :
    Tendsto (fun i => E i * component (E i) (1 + E i*S i) (A i) (B i) (X i) (Z i) (E i*T i))
      l (𝓝 (π * (a*x+b*z) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)))) := by
  have e := tendsto_nhdsWithin_iff.mp hE
  have p : Tendsto (fun _ : ι => π) l (𝓝 π) := tendsto_const_nhds
  have hch : Tendsto (fun i => scaledChord (E i) (T i)) l (𝓝 ((π / 2 * t)^2)) := by
    have argument := ((p.div_const 2).mul (e.1.mul hT))
    have hs := continuous_sinc.continuousAt.tendsto.comp argument
    simpa [scaledChord, Function.comp_def] using (((p.div_const 2).mul hT).mul hs).pow 2
  have hs : Tendsto (fun i => 1 + E i*S i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (e.1.mul hS)
  have d : Tendsto (fun i => scaledSep (E i) (S i) (X i) (Z i) (T i))
      l (𝓝 (x^2+z^2+(π*t)^2)) := by
    have q := ((hX.pow 2).add (hZ.pow 2)).add
      ((((tendsto_const_nhds (x := (4:ℝ))).mul hs).mul (hs.add (e.1.mul hX))).mul hch)
    simpa only [scaledSep, zero_mul, add_zero, mul_one,
      show 4 * (π/2*t)^2 = (π*t)^2 by ring] using q
  have n : Tendsto (fun i => scaledNumerator (E i) (S i) (A i) (B i) (X i) (Z i) (T i))
      l (𝓝 (π * (a*x+b*z))) := by
    simpa [scaledNumerator] using p.mul
      ((hA.mul (hX.add ((((tendsto_const_nhds (x := (2:ℝ))).mul hs).mul e.1).mul hch))).add
        (hB.mul hZ))
  have hp : 0 < x^2+z^2+(π*t)^2 := by positivity
  apply (n.div (d.mul d.sqrt) (mul_pos hp (Real.sqrt_pos.mpr hp)).ne').congr'
  filter_upwards [e.2] with i hi
  exact (component_rescale hi (S i) (A i) (B i) (X i) (Z i) (T i)).symm

theorem rescale_limit {s x z a b t : ℝ} (hd : 0 < x^2 + z^2) :
    Tendsto (fun ε => ε * component ε (1+ε*s) a b x z (ε*t)) (𝓝[>] (0:ℝ))
      (𝓝 (π * (a*x+b*z) / ((x^2+z^2+(π*t)^2) * √(x^2+z^2+(π*t)^2)))) := by
  exact rescale_limit_moving (E := id) (S := fun _ => s) (X := fun _ => x)
    (Z := fun _ => z) (A := fun _ => a) (B := fun _ => b) (T := fun _ => t)
    tendsto_id tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hd

end Dust.Finite
#print axioms Dust.Finite.rescale_limit
