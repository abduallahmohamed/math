import Ring.SignedMirror
import Ring.MirrorForce

noncomputable section
open Dust.Finite Dust.Clock Set Metric MeasureTheory
namespace Dust.Spectral
variable {a : ℝ}
set_option maxHeartbeats 500000

/-- Almost-everywhere agreement with a mirror-symmetric field forces the
continuous disk representative to obey the symmetry even on the boundary. -/
lemma mirror_of_ae {h : 1 < a} {V : DiskVector h} (f : XY → XY)
    (hm : ∀ x ∈ closedRegion 2, f (x.1,-x.2) = ((f x).1,-(f x).2))
    (hf : ∀ᵐ p : Plane ∂volume, Finite.xy p ∈ closedRegion 2 → vectorValue h V (Finite.xy p) = f (Finite.xy p)) :
    Reflection h V := by
  let m := fun x : XY => (x.1,-x.2)
  let T := Finite.xy.symm ∘ m ∘ Finite.xy
  have hc : Continuous m := continuous_fst.prodMk continuous_snd.neg
  have ht : Continuous T := Finite.xy.symm.continuous.comp (hc.comp Finite.xy.continuous)
  have hi : MeasurePreserving Finite.xy.symm volume volume :=
    MeasurePreserving.symm Finite.xy.toHomeomorph.toMeasurableEquiv xy_volume
  have hv : MeasurePreserving m volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hp : MeasurePreserving T volume volume := hi.comp (hv.comp xy_volume)
  have he (p : Plane) : Finite.xy (T p) = m (Finite.xy p) := Finite.xy.apply_symm_apply _
  have hh : (fun p => vectorValue h V (Finite.xy (T p))) =ᵐ[volume.restrict (closedBall 0 2)]
      (fun p => m (vectorValue h V (Finite.xy p))) := by
    apply (ae_restrict_iff' measurableSet_closedBall).mpr
    filter_upwards [hf,hp.quasiMeasurePreserving.ae hf] with p h₁ h₂
    intro hs
    have hx := (in_disk p).mpr hs
    have hy : Finite.xy (T p) ∈ closedRegion 2 := by rw [he]; exact mirror_mem hx
    rw [h₂ hy,he,h₁ hx]
    exact hm _ hx
  have hd : closedBall (0:Plane) 2 ⊆ closure (interior (closedBall 0 2)) := by
    rw [interior_closedBall _ (by norm_num),closure_ball _ (by norm_num)]
  have hg := Measure.eqOn_of_ae_eq hh ((vector_cont h V).comp ht).continuousOn
    (hc.comp (vector_cont h V)).continuousOn hd
  intro x hx
  obtain ⟨p,rfl⟩ := Finite.xy.surjective x
  have hz : vectorValue h V (Finite.xy (T p)) = m (vectorValue h V (Finite.xy p)) := hg ((in_disk p).mp hx)
  rw [he] at hz
  exact hz

theorem mirror_ring {h : 1 < a} {V : DiskVector h} {u : XY → XY} {e : ℝ}
    (hm : ∀ x ∈ closedRegion 2, u (x.1,-x.2) = ((u x).1,-(u x).2))
    (hf : DiskForceEq h V u density (radialPart e 1 0) (radialPart e 0 1)) :
    Reflection h V := by
  let E := signedField u (closedRegion (3/2)) density
  apply mirror_of_ae (fun x => (E (radialPart e 1 0) (deform u x),
    E (radialPart e 0 1) (deform u x))) _ hf
  intro x hx
  obtain ⟨h₁,h₂⟩ := signed_mirror hm e hx
  exact Prod.ext h₁ h₂

end Dust.Spectral
