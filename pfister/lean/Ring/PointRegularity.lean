import Ring.PointRing
import Ring.ThreeOrders
noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

lemma vector_finite (h : 1 < a) (N : ℕ) (hN : 1 < a-N) (v : DiskVector h) :
    ContDiff ℝ N (vectorValue h v) := by
  have hs (w : DiskH h) : ContDiff ℝ N (diskValue h w) :=
    Complex.reCLM.contDiff.comp ((embed_finite N hN (extendH h w)).comp Finite.xy.symm.contDiff)
  exact (hs v.1).prodMk (hs v.2)

theorem field_everywhere {h : 1 < a} {v : DiskVector h} {u : XY → XY} {e : ℝ} {k : NNReal}
    (hc : LocalChart u k (closedRegion (3/2))) (he : e ∈ Ioc (0:ℝ) (1/24))
    (hf : DiskForceEq h v u density (radialPart e 1 0) (radialPart e 0 1)) :
    EqOn (vectorValue h v) (ringField e u) (closedRegion 2) :=
  disk_everywhere (vector_finite h 0 (by simpa using h) v).continuous.continuousOn
    (ringField_cont hc he) (ringField_ae hf)

theorem RegularRoot.point (ha : 1 < a-2) (hn : a ≤ 2*n) (e : ThinIndex) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∀ z, RegularRoot b hn e z → PointBalance e.val (vectorValue h (positionPart h z)) z.2 := by
  intro h b z hz
  exact hz.2.1.everywhere e.property
    ((disk_c2 ha (positionPart h z).1).prodMk (disk_c2 ha (positionPart h z).2))

theorem RegularRoot.regularity (ha : 1 < a-2) (hn : a ≤ 2*n) (e : ThinIndex)
    (N : ℕ) (hN : 1 < a-N) :
    let h : 1 < a := by linarith
    let b : 1 < a-1 := by linarith
    ∀ z, RegularRoot b hn e z →
      let u := vectorValue h (positionPart h z)
      ContDiff ℝ N (deform u) ∧
      ContDiffOn ℝ N (turnAccel (deform u)) (closedRegion 2) ∧
      ContDiffOn ℝ N (ringField e.val u) (closedRegion 2) := by
  intro h b z hz u
  have hx : ContDiff ℝ N (deform u) := contDiff_id.add (vector_finite h N hN _)
  have ht : ContDiffOn ℝ N (turnAccel (deform u)) (closedRegion 2) :=
    ((vector_finite h N hN z.1.val.2).sub contDiff_id).contDiffOn.congr
      (fun x hs => graph_turnD ha z.1 x hs)
  refine ⟨hx,ht,?_⟩
  obtain ⟨k,hc⟩ := hz.2.1.1
  have hs : ContDiffOn ℝ N (fun x => (z.2 / (1+e.val*(deform u x).1)^3,(0:ℝ)))
      (closedRegion 2) := by
    refine (contDiffOn_const.div ((contDiff_const.add
      (contDiff_const.mul hx.fst)).pow 3).contDiffOn ?_).prodMk contDiffOn_const
    intro x hh
    exact pow_ne_zero _ (lt_of_lt_of_le (by norm_num) (chart_radius hc e.property hh)).ne'
  have hp : ContDiff ℝ N speedSq := Clock.speed_smooth.of_le (by simp)
  apply (hs.sub (hp.contDiffOn.smul ht)).congr
  intro x hh
  exact eq_sub_of_add_eq' (RegularRoot.point ha hn e z hz x hh)

end Dust.Spectral
