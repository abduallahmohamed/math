import Ring.PatchDivide

open Filter Topology
namespace Dust.Spectral.Spatial
variable {s r : ℝ} {hs : 3/2 < s} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E → Space → ℝ}

/-- A patch at a center supplies constant patches at all nearby centers. -/
theorem LocalPatch.near_constant {q : ℕ} (hf : LocalPatch hs q r x f) :
    ∀ᶠ y in 𝓝 x, LocalPatch hs q r y (fun _ => f y) := by
  obtain ⟨A,_,ha⟩ := hf
  filter_upwards [ha] with y hy
  exact ⟨fun _ => A y,contDiffAt_const,Eventually.of_forall fun _ => hy⟩

private theorem near_inverse_of_nonzero (hf : ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y f)
    (hr : 1 ≤ r) (hz : ∀ᶠ y in 𝓝 x, ∀ p, f y p ≠ 0)
    (hi : LocalPatch hs 0 r x (fun z p => (f z p)⁻¹)) :
    ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y (fun z p => (f z p)⁻¹) := by
  filter_upwards [hf,hz,hi.near_constant] with y hy hn hc
  exact hy.inverse_initial hr hn hc

theorem near_reciprocal (hf : ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y f)
    (hr : 1 ≤ r) (h0 : f x = -1) :
    ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y (fun z p => (f z p)⁻¹) := by
  apply near_inverse_of_nonzero hf hr _ (hf.self_of_nhds.reciprocal hr h0)
  filter_upwards [hf.self_of_nhds.negative hr (by simp [h0])] with y hy
  exact fun p => (hy p).ne

theorem near_inverse_initial (hf : ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y f)
    (hr : 1 ≤ r) (h0 : ∀ p, f x p ≠ 0)
    (hi : LocalPatch hs 0 r x (fun _ p => (f x p)⁻¹)) :
    ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y (fun z p => (f z p)⁻¹) := by
  apply near_inverse_of_nonzero hf hr _ (hf.self_of_nhds.inverse_initial hr h0 hi)
  have hn := (hf.self_of_nhds.mul hi).neg.negative hr (by
    intro p
    simp only [Pi.neg_apply,Pi.mul_apply,mul_inv_cancel₀ (h0 p)])
  filter_upwards [hn] with y hy
  intro p he
  simpa [he] using hy p

theorem near_inverse_one (hf : ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y f)
    (hr : 1 ≤ r) (h0 : ∀ p, f x p = 1) :
    ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y (fun z p => (f z p)⁻¹) := by
  apply near_inverse_initial hf hr (by simp [h0])
  simp only [h0,inv_one]
  exact localPatch_one hs hr x

theorem near_sqrt_one (hf : ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y f)
    (hr : 1 ≤ r) (h0 : ∀ p, f x p = 1) :
    ∀ᶠ y in 𝓝 x, LocalPatch hs 0 r y (fun z p => Real.sqrt (f z p)) := by
  have hx := hf.self_of_nhds
  have hp := hx.neg.negative hr (by simp [h0])
  filter_upwards [hf,hp,(hx.inverse_one hr h0).near_constant,
    (hx.sqrt_one hr h0).near_constant] with y hy hn hi hsqrt
  have hpos (p : Space) : 0 < f y p := by simpa using hn p
  have hq := (hy.mul hi).sqrt_one hr (fun p => mul_inv_cancel₀ (hpos p).ne')
  apply (hsqrt.mul hq).congr
  filter_upwards with z
  funext p
  simp only [Pi.mul_apply]
  rw [← Real.sqrt_mul (hpos p).le,← mul_assoc,mul_comm (f y p),
    mul_assoc,mul_inv_cancel₀ (hpos p).ne',mul_one]

end Dust.Spectral.Spatial
