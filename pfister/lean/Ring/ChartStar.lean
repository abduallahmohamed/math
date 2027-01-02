import Ring.CurrentConserved
import Ring.ReducedRic
noncomputable section
open Dust.Finite Dust.Clock Dust.RelMotion Real Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
set_option maxHeartbeats 1800000
variable {δ ε t : ℝ} {W V : XY → XY} {H : XY → Tensor} {f : Dust.Fields}

theorem ChartFields.clocks (h : ChartFields δ ε t W V H f) (hs : AxialFields f) :
    ∀ x ∈ f.support, 0 < f.u x 0 ∧ pairing (f.g x) (f.u x) (f.u x) = -1 := by
  obtain ⟨T,hx,_,_,ht⟩ := h.matter.2.2
  intro x hh
  obtain ⟨a,θ,ha,rfl⟩ := (ht f h.density x).mp hh
  have hb := (ht f h.density (T.point a 0)).mpr ⟨a,0,ha,rfl⟩
  rw [← spin_base T a θ,hs.flow θ _ hb,hs.metric,at_meridian_point hx]
  refine ⟨h.future_base (rad_disk ha),?_⟩
  rw [h.metric _ (rad_disk ha),h.velocity _ (rad_disk ha)]
  exact (h.matter.1.2.2.2.2.2 _ (rad_small (rad_disk ha))).2.1

theorem ChartFields.star (h : ChartFields δ ε t W (sectionVelocity W) H f)
    (hd : 0 < δ) (he : ε ∈ Ioc (0:ℝ) (1/24)) (hw : BaselineChart W)
    (hc : CurrentRegular f) (hs : AxialFields f)
    (hi : ∀ i j, ContDiff ℝ ∞ (fun x => f.gi x i j))
    (ht : ∀ x, f.g x 0 0 < 0)
    (hp : ∀ x (v : Vec), v 0 = 0 → v ≠ 0 → 0 < pairing (f.g x) v v)
    (hf : ∀ x ∈ f.support, ∀ a, f.acceleration a x = 0)
    (hr : ∀ x i j, f.reducedRic i j x = 8 * π * f.traceReverse f.stress i j x)
    (hg : f.contracted = 0) (ho : f.Isolated) :
    ∃ T, Star f T := by
  obtain ⟨T,hx,hv,_,_⟩ := h.matter.2.2
  have hu : ∀ x ∈ f.support, pairing (f.g x) (f.u x) (f.u x) = -1 :=
    fun x hn => (h.clocks hs x hn).2
  have eq : f.Equations :=
    ⟨hc.metric,hi,h.spatial.smooth,hc.velocity,hc.symm,hc.inverse,ht,hp,h.spatial.sign,
      fun x hn => (h.clocks hs x hn).1,hu,hf,h.conserved hd he hw hc hs,
      f.einstein_of_reduced hg hr h.spatial.sign hu⟩
  exact ⟨T,SliceStar.star ⟨eq,ho,hs.metric,h.spatial.axial,hs.flow,
    matter_interior h.spatial hx,⟨_,h.momentum hd hx⟩,h.circulation he.1 hw hx hv⟩⟩
end Dust.Spectral
