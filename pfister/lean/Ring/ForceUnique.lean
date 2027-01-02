import Ring.DiskParameters
noncomputable section
open Set Dust.Finite Metric MeasureTheory
namespace Dust.Spectral
variable {r : ℝ} {h : 1 < r} {x y : DiskVector h} {u v : XY → XY}
  {w : XY → ℝ} {U V : XY → Scalar}
set_option maxHeartbeats 700000

lemma vectorValue_ext (he : EqOn (vectorValue h x) (vectorValue h y) (closedRegion 2)) :
    x = y := by
  have hh (a b : DiskH h) (hh : EqOn (diskValue h a) (diskValue h b) (closedRegion 2)) :
      a = b := by
    have hk := (restrict_iff h a.val b.val).mpr (fun _ hp => hh hp)
    change restrictH h (extendH h a) = restrictH h (extendH h b) at hk
    rwa [restrict_extend,restrict_extend] at hk
  exact Prod.ext (hh _ _ fun _ hp => congrArg Prod.fst (he hp))
    (hh _ _ fun _ hp => congrArg Prod.snd (he hp))

lemma vector_cont (h : 1 < r) (x : DiskVector h) :
    Continuous (fun p => vectorValue h x (xy p)) := by
  have hv (a : DiskH h) : Continuous (fun p => diskValue h a (xy p)) := by
    simp only [diskValue,xy.symm_apply_apply]
    exact Complex.continuous_re.comp (sobolevEmbed h (extendH h a)).continuous
  exact (hv x.1).prodMk (hv x.2)

lemma in_disk (p : Plane) : xy p ∈ closedRegion 2 ↔ p ∈ closedBall (0:Plane) 2 := by
  change (xy p).1^2+(xy p).2^2 ≤ (2:ℝ)^2 ↔ _
  rw [xy_norm_sq,mem_closedBall,dist_zero_right]
  exact sq_le_sq₀ (norm_nonneg _) (by norm_num)

theorem DiskForceEq.unique (hx : DiskForceEq h x u w U V) (hy : DiskForceEq h y u w U V) :
    x = y := by
  have he : (fun p => vectorValue h x (xy p)) =ᵐ[volume.restrict (closedBall 0 2)]
      (fun p => vectorValue h y (xy p)) := by
    apply (ae_restrict_iff' measurableSet_closedBall).mpr
    filter_upwards [hx,hy] with p ha hb
    intro hp
    exact (ha ((in_disk p).mpr hp)).trans (hb ((in_disk p).mpr hp)).symm
  have hd : closedBall (0:Plane) 2 ⊆ closure (interior (closedBall 0 2)) := by
    rw [interior_closedBall _ (by norm_num),closure_ball _ (by norm_num)]
  have he' := Measure.eqOn_of_ae_eq he (vector_cont h x).continuousOn (vector_cont h y).continuousOn hd
  apply vectorValue_ext
  intro p hp
  obtain ⟨q,rfl⟩ := xy.surjective p
  exact he' ((in_disk q).mp hp)

theorem DiskForceEq.change_extension (hx : DiskForceEq h x u w U V)
    (he : EqOn u v (closedRegion 2)) : DiskForceEq h x v w U V := by
  have hd (p : XY) (hp : p ∈ closedRegion 2) : deform u p = deform v p := by
    rw [deform,deform,he hp]
  have hs : (fun i : closedRegion (3/2) => deform u i) =
      (fun i : closedRegion (3/2) => deform v i) := by
    funext i
    apply hd
    have hq : i.val.1^2+i.val.2^2 ≤ (3/2:ℝ)^2 := i.property
    change i.val.1^2+i.val.2^2 ≤ (2:ℝ)^2
    linarith
  filter_upwards [hx] with p hp
  intro hq
  simpa only [signedField,hs,hd _ hq] using hp hq
end Dust.Spectral
