import Ring.SpatialSource
noncomputable section
open LineDeriv Laplacian TemperedDistribution MeasureTheory
open scoped SchwartzMap Real ContDiff
namespace Dust.Spectral.Spatial
set_option maxHeartbeats 1400000

open Filter Topology
variable {s : ℝ} {n : ℕ}

def columnFlux (hs : 3/2 < s-1) (u : Vec) (i : Fin 3) (x : Coeff) :=
  D i (represent 0 x) -
    ∑ j, D j (represent 0 (weakProduct hs (correction hs u i j) x))

def PiolaLaw (hs : 3/2 < s-1) (u v : Vec) (b : Coeff) : Prop :=
  (∑ i, columnFlux hs u i (v i)) = represent (s-1) (pushSource hs u b) ∧
  ∀ i j, columnFlux hs u j (v i) = columnFlux hs u i (v j)

theorem columnFlux_eq (hs : 3/2 < s-1) (u v : Vec) (i k : Fin 3) :
    columnFlux hs u i (v k) =
      D i (represent 0 (v k)) - represent (0-1) (weakRow hs i k (correction hs u) v) := by
  rw [weakRow_eq,map_sum]
  simp only [diff_spec,columnFlux]

theorem piola_equation (hs : 3/2 < s-1) {u v : Vec} {b : Coeff} (hp : PiolaLaw hs u v b) :
    Equation v (assemble (weakRow hs) (correction hs u) v +
      (lower (by linarith : 0-1 ≤ s-1) (pushSource hs u b),0)) := by
  constructor
  · have hd := hp.1
    simp_rw [columnFlux_eq hs u v] at hd
    rw [Finset.sum_sub_distrib] at hd
    rw [Prod.fst_add,map_add,assemble_div,map_sum,lower_spec]
    exact (eq_add_of_sub_eq' hd).symm
  intro i j
  have h := hp.2 i j
  rw [columnFlux_eq hs u v,columnFlux_eq hs u v] at h
  simp only [Prod.snd_add,add_zero,assemble_rot,map_sub,rot3,fields]
  rw [eq_add_of_sub_eq h]
  abel

def forceLift (hs : 3/2 < s-1) (hn : s ≤ 2*n) (z : Vec × Vec × Coeff) :=
  motionSolve hs hn (z.1,z.2.1,(pushSource hs z.1 z.2.2,0))

theorem forceLift_smooth (hs : 3/2 < s-1) (hn : s ≤ 2*n) (v : Vec) (b : Coeff) :
    ContDiffAt ℝ ∞ (forceLift hs hn) (0,v,b) := by
  have ht := (source_smooth hs).comp
    (show ContDiff ℝ ∞ (fun z : Vec × Vec × Coeff => (z.1,z.2.2)) by fun_prop)
  exact (motion_smooth hs hn v (pushSource hs 0 b,0)).comp
    (f := fun z : Vec × Vec × Coeff => (z.1,z.2.1,(pushSource hs z.1 z.2.2,0))) _
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
      (ht.contDiffAt.prodMk contDiffAt_const)))

theorem forceLift_eq (hs : 3/2 < s-1) (hn : s ≤ 2*n) :
    ∀ᶠ u in 𝓝 (0 : Vec), ∀ (v : Vec) (b : Coeff), PiolaLaw hs u v b →
      fields s (forceLift hs hn (u,v,b)) = fields 0 v := by
  filter_upwards [motion_recovery hs hn] with u h
  intro v b hp
  apply h v (pushSource hs u b,0) _ _ (piola_equation hs hp)
  exact ⟨(lower_spec _ _).symm,fun i j => by simp⟩

end Dust.Spectral.Spatial
