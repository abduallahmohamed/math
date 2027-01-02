import Ring.ArcStable
noncomputable section
open Dust.Finite Set Filter Topology
namespace Dust.Spectral
abbrev ArcMatrix := XY →L[ℝ] XY

theorem arc_tube {Z K : Type} [TopologicalSpace Z] [Zero Z]
    [TopologicalSpace K] [CompactSpace K]
    (B C : Z → K → ArcMatrix)
    (hb : Continuous (Function.uncurry B)) (hc : Continuous (Function.uncurry C))
    (h0 : ∀ k, B 0 k = 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in 𝓝 (0 : Z), ∀ k, ∀ A : ArcMatrix, A.comp (B z k) = C z k →
      ∀ v : XY, ‖A v - C 0 k v‖ ≤ δ * ‖v‖ := by
  let S : Set (Z × K) := {p | IsUnit (B p.1 p.2) ∧
    ‖C p.1 p.2 * Ring.inverse (B p.1 p.2) - C 0 p.2‖ < δ}
  have hs : ({0} : Set Z) ×ˢ (univ : Set K) ⊆ interior S := by
    rintro ⟨z,k⟩ ⟨hz,_⟩
    obtain rfl : z = 0 := hz
    have h1 : IsUnit (B 0 k) := by rw [h0]; exact isUnit_one
    have hi : ContinuousAt Ring.inverse (B 0 k) := by
      rw [h0]
      exact NormedRing.inverse_continuousAt (1 : ArcMatrixˣ)
    have hin := hi.comp (x := ((0:Z),k)) hb.continuousAt
    have hfix : Continuous (fun p : Z × K => C 0 p.2) :=
      hc.comp (continuous_const.prodMk continuous_snd)
    have hn := ((hc.continuousAt.mul hin).sub hfix.continuousAt).norm
    apply mem_interior_iff_mem_nhds.mpr
    have hu : ∀ᶠ p in 𝓝 ((0:Z),k), IsUnit (B p.1 p.2) :=
      (hb.tendsto (0,k)) (Units.isOpen.mem_nhds h1)
    have he := hn.eventually (gt_mem_nhds (show _ < δ by simpa [Function.uncurry,h0] using hd))
    filter_upwards [hu,he] with p hp he' using ⟨hp,he'⟩
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hs
  filter_upwards [hU.mem_nhds (hu (mem_singleton 0))] with z hz
  intro k A ha v
  obtain ⟨h1,h2⟩ := show (z,k) ∈ S from interior_subset (h ⟨hz,hv (mem_univ k)⟩)
  change A * B z k = C z k at ha
  change ‖C z k * Ring.inverse (B z k) - C 0 k‖ < δ at h2
  rw [← ha,mul_assoc,Ring.mul_inverse_cancel _ h1,mul_one] at h2
  exact ((A - C 0 k).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h2.le (norm_nonneg v))
end Dust.Spectral
