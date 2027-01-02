import Ring.LowerResidual
noncomputable section
open Filter Topology Set Metric
namespace Dust.Spectral
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

def RegularRoot {a : ℝ} {n : ℕ} (b : 1 < a-1) (hn : a ≤ 2*n) (e : ThinIndex) :
    let h : 1 < a := by linarith
    (motionGraph h × ℝ) → Prop :=
  let h : 1 < a := by linarith
  fun z => thinResidual b hn e z = 0 ∧
    NewtonBalance e.val (vectorValue h (positionPart h z)) z.2 ∧ 0 < z.2 ∧
    (∃ B : (motionGraph h × ℝ) ≃L[ℝ] (mirrorDisk h × ℝ),
      ∀ v, fderiv ℝ (thinResidual b hn e) z v = mirrorIn h (B v)) ∧
    ∃ U ∈ 𝓝 z, ∀ w ∈ U, thinResidual b hn e w = 0 → w = z

lemma root_near (s : ℕ) (hs : 4 ≤ s) {n : ℕ} (hn : (s:ℝ) ≤ 2*n) :
    let h : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
    let b : 1 < (s:ℝ)-1 := by
      have : (4:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    ∃ t ∈ 𝓝 (0 : motionGraph h × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, thinResidual b hn ⟨e,he⟩ z = 0 → RegularRoot b hn ⟨e,he⟩ z := by
  intro h b
  have h4 : (4:ℝ) ≤ s := by exact_mod_cast hs
  have ha : 1 < (s:ℝ)-2 := by linarith
  obtain ⟨u,hu,hb⟩ := newton_near ha hn
  obtain ⟨r,hr,hsu,hsol⟩ := thin_branch s hs hn u hu
  refine ⟨ball 0 r,ball_mem_nhds _ hr,?_⟩
  filter_upwards [hb,hsol] with e he hf
  intro hi z hz hz'
  have hc := ball_subset_closedBall hz
  obtain ⟨hw,hp⟩ := he hi z (hsu hc) hz'
  refine ⟨hz',hw,hp,(hf hi).2 z hc,closedBall 0 r,
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall,?_⟩
  exact fun w hw' hw'' => (hf hi).1.unique ⟨hw',hw''⟩ ⟨hc,hz'⟩

lemma root_lower_near (s k : ℕ) (hk : 4 ≤ k) (hks : k ≤ s) {n : ℕ} (hn : (s:ℝ) ≤ 2*n) :
    let ha : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
    let hb : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
    let h : (k:ℝ) ≤ s := by exact_mod_cast hks
    let bb : 1 < (k:ℝ)-1 := by
      have : (4:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    let ba : 1 < (s:ℝ)-1 := by linarith
    ∃ t ∈ 𝓝 (0 : motionGraph ha × ℝ), ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ he : e ∈ Ioc (0:ℝ) (1/24),
      ∀ z ∈ t, thinResidual ba hn ⟨e,he⟩ z = 0 →
        RegularRoot bb (h.trans hn) ⟨e,he⟩ (lowerState ha hb h z) := by
  intro ha hb h bb ba
  let P := fun (e : ThinIndex) z => thinResidual ba hn e z = 0 →
    thinResidual bb (h.trans hn) e (lowerState ha hb h z) = 0
  let Q := fun (e : ThinIndex) z => thinResidual bb (h.trans hn) e z = 0 →
    RegularRoot bb (h.trans hn) e z
  exact near_pair (P:=P) (Q:=Q) (fun e z => thinResidual ba hn e z = 0 →
    RegularRoot bb (h.trans hn) e (lowerState ha hb h z)) (lower_tendsto ha hb h)
    (lower_residual ba bb h hn (h.trans hn)) (root_near k hk (h.trans hn))
    fun _ _ hp hq hz => hq (hp hz)

end Dust.Spectral
