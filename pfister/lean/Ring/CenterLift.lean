import Ring.SymmetricOperator

noncomputable section
open Real Dust.Clock Dust.Finite Set MeasureTheory
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

lemma horizontal_graph (ha : 1 < a-2) :
    let h : 1 < a := by linarith
    (horizontal h,0) ∈ motionGraph h := by
  intro h
  apply graph_converse ha (mirror_horizontal h) (mirrorDisk h).zero_mem
  intro r hr
  have hh : lapValue h (horizontal h) r = fun _ => 1 := by
    funext θ
    rw [lapValue,horizontal_apply h (turned_mem hr θ)]
    simp [encode]
  rw [hh]
  funext θ
  simp [lapValue,encode,vectorValue,diskValue]

lemma horizontal_gravity (ha : 1 < a-1) (hn : a ≤ 2*n) :
    let h : 1 < a := by linarith
    gravityMap ha hn (horizontal h) = 0 := by
  intro h
  let Z := diskResult h (gravityLinear ha hn (horizontal h))
  have hp : PureMode h (horizontal h) 0 := by
    intro r hr θ
    have hm : (r*cos θ,r*sin θ) ∈ closedRegion 2 := by
      simpa [turnXY] using turned_mem hr θ
    rw [Function.comp_apply,horizontal_apply h hm,amplitude,horizontal_apply h (axis_mem hr),
      zpow_zero,mul_one]
    rfl
  have he (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) (θ : ℝ) :
      asC (vectorValue h Z (r*cos θ,r*sin θ)) = 0 := by
    have hz : sampleMap h (turnXY θ (r,0)) (gravityLinear ha hn (horizontal h)) = 0 := by
      rw [gravity_turn ha hn _ hr θ hp,gravity_integral ha hn _ hr]
      have hk : modeKernel normalizedWeight (asC ∘ vectorValue h (horizontal h)) r = 0 := by
        funext y
        by_cases hy : y ∈ closedRegion 2
        · simp [modeKernel,horizontal_apply h hy,horizontal_apply h (axis_mem hr)]
        · have hw : 1 ≤ rad y := by
            change ¬ y.1^2+y.2^2 ≤ (2:ℝ)^2 at hy
            exact le_sqrt_of_sq_le (by linarith)
          simp [modeKernel,normalizedWeight_spec.1.vacuum _ hw]
      simp [hk]
    rw [sampleMap_apply] at hz
    change lapValue h Z r θ = 0 at hz
    rw [lap_conj] at hz
    simpa [rawLap,turnXY] using hz
  have hf (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 2) : amplitude h Z r = 0 := by
    simpa [amplitude,asC] using congrArg Complex.re (he r hr 0)
  have hm : PureMode h Z 0 := by
    intro r hr θ
    rw [Function.comp_apply,he r hr θ,hf r hr]
    simp
  rw [gravityMap_apply]
  exact disk_zero (mode_constant ha Z hm hf (Or.inl rfl))

theorem center_lift (ha : 1 < a-2) (hn : a ≤ 2*n) :
    ∃ z, symmetricOperator ha hn z = (0,1) := by
  let h : 1 < a := by linarith
  let b : 1 < a-1 := by linarith
  refine ⟨(⟨(horizontal h,0),horizontal_graph ha⟩,0),Prod.ext (Subtype.ext ?_) ?_⟩
  · change clockTimes h 0 + diskResult h (gravityMap b hn (horizontal h)) -
      (0:ℝ) • horizontal h = 0
    rw [horizontal_gravity b hn,map_zero,zero_smul,sub_zero,zero_add]
    rfl
  · exact center_translation (fun _ hx => horizontal_apply h hx)

end Dust.Spectral
