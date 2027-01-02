import Ring.ArcRotate
import Ring.ArcScalar

open Real Set
namespace Dust.Spectral

private lemma arc_frame_zero {t x y : ℝ} (ha : cos t * x + sin t * y = 0)
    (hb : cos t * y - sin t * x = 0) : x = 0 ∧ y = 0 := by
  constructor
  · linear_combination cos t * ha - sin t * hb - x * sin_sq_add_cos_sq t
  · linear_combination sin t * ha + cos t * hb - y * sin_sq_add_cos_sq t

/-- The vacuum variational equation admits no nonzero orbit satisfying
both reflection boundary conditions over one half-turn. -/
theorem arc_kernel {f : ℝ → OrbitState}
    (h : ∀ t ∈ Icc (0:ℝ) π, HasDerivWithinAt f (vacuumODE t (f t)) (Icc 0 π) t)
    (h0 : gate (f 0) = 0) (he : gate (f π) = 0) : ∀ t ∈ Icc (0:ℝ) π, f t = 0 := by
  have hy0 : (f 0).1.2 = 0 := congrArg Prod.fst h0
  have hu0 : (f 0).2.1 = 0 := congrArg Prod.snd h0
  have hye : (f π).1.2 = 0 := congrArg Prod.fst he
  have hue : (f π).2.1 = 0 := congrArg Prod.snd he
  intro t ht
  obtain ⟨ha,hb,hp,hq⟩ := arc_scalar
    (A := fun r => radialA r (f r)) (B := fun r => radialB r (f r))
    (P := fun r => radialP r (f r)) (Q := fun r => radialQ r (f r))
    (fun r hr => (arc_rotate (h r hr)).1)
    (fun r hr => (arc_rotate (h r hr)).2.1)
    (fun r hr => (arc_rotate (h r hr)).2.2.1)
    (fun r hr => (arc_rotate (h r hr)).2.2.2)
    (by simp [radialB,hy0]) (by simp [radialB,hye])
    (by simp [radialP,radialB,hy0,hu0]) (by simp [radialP,radialB,hye,hue]) t ht
  unfold radialP at hp
  unfold radialQ at hq
  rw [hb,add_zero] at hp
  rw [ha,add_zero] at hq
  obtain ⟨hx,hy⟩ := arc_frame_zero (t := t) (x := (f t).1.1) (y := (f t).1.2) ha hb
  obtain ⟨hu,hv⟩ := arc_frame_zero hp hq
  exact Prod.ext (Prod.ext hx hy) (Prod.ext hu hv)

end Dust.Spectral
