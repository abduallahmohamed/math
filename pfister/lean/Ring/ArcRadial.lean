import Ring.ArcResponse
import Ring.ArcTrack
import Ring.ArcImplicit
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

lemma arc_rescale (e t r q : ℝ) (u : XY → XY) (v : OrbitState) :
    arcRhs e t q u v =
      ((arcRhs e t r u v).1,(speedSq (r,0) / speedSq (q,0)) • (arcRhs e t r u v).2) := by
  unfold arcRhs collarAccel
  rw [smul_smul,show speedSq (r,0) / speedSq (q,0) * (speedSq (r,0))⁻¹ =
    (speedSq (q,0))⁻¹ by field_simp [(clock_positive (r,0)).ne']]

def RadialArcs (J : ArcPath →L[ℝ] ArcPath) (e t : ℝ) (u : XY → XY) :=
  ∀ r : CollarRadius, ∃ ψ : ℝ → ArcData,
    (∀ᶠ q in 𝓝[Icc (7/4:ℝ) 2] r.val, ∀ s, (ψ q).1 s = arcOrbit u q s) ∧
    ∀ᶠ q in 𝓝 r.val, ContDiffAt ℝ ∞ ψ q ∧ ∃ g : ArcPath,
      (∀ s, g s = arcRhs e t q u ((ψ q).1 s)) ∧
      (ψ q).1 = arcLaunch (ψ q).2 + J g ∧ arcGate (ψ q).1 = 0

theorem ArcRegular.radial {J : ArcPath →L[ℝ] ArcPath} {e t : ℝ} {u : XY → XY}
    (h : ArcRegular J e t u)
    (hj : ∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v)
    (hb : NewtonBalance e u t) (he : e ∈ Ioc (0:ℝ) (1/24))
    (hu : ContDiff ℝ 2 u) : RadialArcs J e t u := by
  obtain ⟨p,hp,ht⟩ := arc_track hu
  intro r
  obtain ⟨G,hg,hgn,hn,hi⟩ := h.response hb he r (ht r).1
  have hz : ∀ᶠ q in 𝓝[Icc (7/4:ℝ) 2] r.val, (p q).1 = arcLaunch (p q).2 +
      J (arcScale (speedSq (r.val,0) / speedSq (q,0)) (G (p q).1)) ∧ arcGate (p q).1 = 0 := by
    filter_upwards [self_mem_nhdsWithin,((hp.fst.tendsto r.val).eventually hn).filter_mono
      nhdsWithin_le_nhds] with q hq hG
    obtain ⟨f,g,b,_,hf,hg',hx,hy,_⟩ := h ⟨q,hq⟩
    have hfp : f = (p q).1 := ContinuousMap.ext fun s => (hf s).trans ((ht q).1 s).symm
    rw [hfp] at hx hg' hy
    have hbq := (ht q).2 J hj g b hx
    rw [hbq] at hx
    have heq : g = arcScale (speedSq (r.val,0) / speedSq (q,0)) (G (p q).1) := by
      apply ContinuousMap.ext
      intro s
      rw [hg',arcScale_apply,hG]
      exact arc_rescale e t r q u _
    exact ⟨heq ▸ hx,hy⟩
  obtain ⟨ψ,ha,hψ⟩ := arc_implicit J G r p hp hg hgn hi r.property hz
  refine ⟨ψ,?_,?_⟩
  · filter_upwards [ha] with q hq
    rw [hq]
    exact (ht q).1
  · have hc : Tendsto (fun q => (ψ q).1) (𝓝 r.val) (𝓝 (p r.val).1) := by
      rw [← ha.self_of_nhdsWithin r.property]
      exact hψ.self_of_nhds.1.fst.continuousAt
    filter_upwards [hψ,hc.eventually hn] with q hq hG
    refine ⟨hq.1,_,?_,hq.2⟩
    intro s
    rw [arcScale_apply,hG]
    exact (arc_rescale e t r q u _).symm

theorem radial_branch :
    let h : 1 < ((6:ℕ):ℝ) := by norm_num
    let b : 1 < ((6:ℕ):ℝ)-1 := by norm_num
    ∃ J : ArcPath →L[ℝ] ArcPath,
      (∀ (f : ArcPath) (s : ArcTime), (J f) s = ∫ v in (0:ℝ)..s.val, pathExtend f v) ∧
      ∀ U ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ),
        ∃ he : e ∈ Ioc (0:ℝ) (1/24), ∃ z ∈ U,
          RegularRoot (n:=3) b (by norm_num) ⟨e,he⟩ z ∧
          RadialArcs J e z.2 (vectorValue h (positionPart h z)) := by
  intro h b
  obtain ⟨J,hj,hb⟩ := arc_branch
  refine ⟨J,hj,?_⟩
  intro U hU
  filter_upwards [hb U hU] with e hw
  obtain ⟨he,z,hz,hr,ha⟩ := hw
  exact ⟨he,z,hz,hr,ha.radial hj hr.2.1 he (vector_finite h 2 (by norm_num) _)⟩
end Dust.Spectral
