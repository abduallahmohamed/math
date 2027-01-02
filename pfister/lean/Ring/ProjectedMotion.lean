import Ring.GravityAverage
import Ring.LapAverage

noncomputable section
open Dust.Finite Dust.Clock Set
namespace Dust.Spectral
variable {a : ℝ} {n : ℕ}
set_option maxHeartbeats 900000

def SmoothLaps (h : 1 < a) (V : DiskVector h) :=
  ∀ r ∈ Ioc (0:ℝ) 2, ContDiff ℝ 2 (lapValue h V r)

theorem projected_motion (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) (k : ℤ) :
    let h : 1 < a := by linarith
    SymLap h V → SmoothLaps h V → LinearMotion ha hn V →
    ∀ r ∈ Ioc (0:ℝ) 2,
      sampleMap h (r,0) (gravityLinear ha hn (waveDisk h k V)) =
      ((p normalizedWeight r*((2-(k:ℝ))^2*amplitude h (waveDisk h (2-k) V) r):ℝ):ℂ) := by
  intro h hs hc he r hr
  have ht : gravityLap ha hn V r =
      fun t => -(p normalizedWeight r:ℂ) * deriv (deriv (lapValue h V r)) t := by
    funext t
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_right (he r hr t)
  rw [gravity_average ha hn k V hr,ht,avg_mul,waveAvg_accel _ _ (lap_periodic h V r) (hc r hr),
    lap_average hs _ hr,show -(k-2) = 2-k by ring]
  push_cast
  ring

theorem projected_pair (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) (m : ℕ) (hm : 1 ≤ m) :
    let h : 1 < a := by linarith
    let X := waveDisk h (1-(m:ℤ)) V
    let Y := waveDisk h (1+(m:ℤ)) V
    SymLap h V → SmoothLaps h V → LinearMotion ha hn V →
    Y = 0 ∧ (m ≠ 1 → X = 0) ∧
      ∀ x ∈ closedRegion 2, vectorValue h X x = (amplitude h X 2,0) := by
  intro h X Y hs hc he
  apply disk_pair_rigidity ha hn X Y hm (wave_pure hs _) (wave_pure hs _)
  · intro r hr
    have ht := projected_motion ha hn V (1-(m:ℤ)) hs hc he r hr
    rw [show 2-(1-(m:ℤ)) = 1+m by ring] at ht
    push_cast at ht ⊢
    rw [show (2:ℂ)-(1-m) = 1+m by ring] at ht
    exact ht
  · intro r hr
    have ht := projected_motion ha hn V (1+(m:ℤ)) hs hc he r hr
    rw [show 2-(1+(m:ℤ)) = 1-m by ring] at ht
    push_cast at ht ⊢
    rw [show (2:ℂ)-(1+m) = 1-m by ring] at ht
    exact ht

theorem projected_zero (ha : 1 < a-1) (hn : a ≤ 2*n)
    (V : DiskVector (show 1 < a by linarith)) :
    let h : 1 < a := by linarith
    SymLap h V → SmoothLaps h V → LinearMotion ha hn V →
    ∀ k : ℤ, k ≠ 0 → waveDisk h k V = 0 := by
  intro h hs hc he k hk
  rcases lt_trichotomy k 1 with hl|hl|hl
  · let m := (1-k).toNat
    have hm : 1 ≤ m := by omega
    have hh := (projected_pair ha hn V m hm hs hc he).2.1 (by omega)
    rwa [show 1-(m:ℤ) = k by omega] at hh
  · subst k
    apply disk_radial_kernel ha hn _ (wave_pure hs 1)
    intro r hr
    have ht := projected_motion ha hn V 1 hs hc he r hr
    norm_num at ht ⊢
    exact ht
  · let m := (k-1).toNat
    have hm : 1 ≤ m := by omega
    have hh := (projected_pair ha hn V m hm hs hc he).1
    rwa [show 1+(m:ℤ) = k by omega] at hh

end Dust.Spectral
