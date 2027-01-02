import Ring.ChartStar

noncomputable section
open Filter Topology
namespace Dust.Spectral

private lemma space_sum (v : Vec) (g : Space → ℝ) (x : Space) :
    fderiv ℝ g x (spacePart v) = ∑ j : Index, v j * partialD j g x := by
  have h : spacePart v = ∑ j : Index, v j • spacePart (basis j) := by
    ext k
    simp [Finset.sum_apply, spacePart, basis, Pi.single_apply]
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul, partialD]

/-- Passing to coordinate time cancels the derivative of the clock factor. -/
theorem projected_accel {f : Dust.Fields} (hc : CurrentRegular f) {x : Space} {v : Vec}
    (hv : f.u x = f.u x 0 • v) (hp : 0 < f.u x 0) (i : Index) :
    f.acceleration i x - v i * f.acceleration 0 x =
      (f.u x 0)^2 * (fderiv ℝ (fun y => f.u y i / f.u y 0) x (spacePart v) +
        RelMotion.project (fun a b c => f.Γ a b c x) v i) := by
  let q : Space → ℝ := fun y => f.u y i / f.u y 0
  have hu (j : Index) := (hc.velocity j).differentiable (by simp) x
  have hq : DifferentiableAt ℝ q x := by
    unfold q
    simp only [div_eq_mul_inv]
    exact (hu i).mul ((hu 0).inv hp.ne')
  have hloc : (fun y => f.u y i) =ᶠ[𝓝 x] (fun y => f.u y 0 * q y) := by
    filter_upwards [(hu 0).continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact (mul_div_cancel₀ _ hy.ne').symm
  have he (j : Index) : f.u x j = f.u x 0 * v j := congrFun hv j
  have hqx : q x = v i := by
    unfold q
    exact (div_eq_iff hp.ne').mpr ((he i).trans (mul_comm _ _))
  have hder (j : Index) : partialD j (fun y => f.u y i) x =
      f.u x 0 * partialD j q x + v i * partialD j (fun y => f.u y 0) x := by
    rw [← hqx, ← partialD_prod (hu 0) hq]
    exact DFunLike.congr_fun (hloc.fderiv_eq (𝕜 := ℝ)) _
  rw [space_sum]
  unfold Dust.Fields.acceleration RelMotion.project
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hder,he j]
  have hΓ : (∑ k, (f.Γ i j k x - v i * f.Γ 0 j k x) * v j * v k) =
      v j * ∑ k, f.Γ i j k x * v k - v i * v j * ∑ k, f.Γ 0 j k x * v k := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hs (m : Index) : (∑ k, f.Γ m j k x * f.u x k) =
      f.u x 0 * ∑ k, f.Γ m j k x * v k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [he k]; ring
  rw [hΓ,hs,hs]
  unfold q
  ring
end Dust.Spectral
