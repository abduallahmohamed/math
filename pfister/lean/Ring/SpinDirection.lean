import Ring.ShapeWitness
noncomputable section
open Dust.Finite Dust.Clock Set Filter Topology
open scoped ContDiff
namespace Dust.Spectral
variable {a b : ℝ} {n : ℕ}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

def pathRadius (bb : 1 < b-1) (e : ℝ) (Y : DiskInput bb) : DiskH (show 1 < b by linarith) :=
  let hb : 1 < b := by linarith
  e • (xCoord hb + (diskArgs bb Y).1.1)

def pathSpin (bb : 1 < b-1) (e t : ℝ) (Y : DiskInput bb) : DiskVector (show 1 < b by linarith) :=
  let hb : 1 < b := by linarith
  let B := spinInv hb (pathRadius bb e Y)
  t • (B (B (B (horizontal hb).1)),(0 : DiskH hb))

lemma pathRadius_smooth (bb : 1 < b-1) (e : ℝ) :
    ContDiff ℝ ∞ (pathRadius bb e) := by
  have h : ContDiff ℝ ∞ (diskArgs bb) :=
    (contDiff_id : ContDiff ℝ ∞ (id : DiskParams bb → DiskParams bb))
  exact (contDiff_const (c:=e)).smul ((contDiff_const (c:=xCoord (show 1 < b by linarith))).add h.fst.fst)

lemma pathRadius_near (bb : 1 < b-1) (e : ℝ) (Y : DiskInput bb) :
    let hb : 1 < b := by linarith
    ‖diskMul hb (pathRadius bb e Y)‖ < 1 →
    ∀ᶠ V in 𝓝 Y, ‖diskMul hb (pathRadius bb e V)‖ < 1 := by
  intro hb hs
  have hc : ContDiff ℝ ∞ (diskMul hb) := by
    unfold diskMul
    exact contDiff_const.clm_comp (((strongMul hb).contDiff.comp
      (extendH hb).contDiff).clm_comp contDiff_const)
  have ht : Continuous (fun V => ‖diskMul hb (pathRadius bb e V)‖) :=
    (continuous_norm (E:=DiskH hb →L[ℝ] DiskH hb)).comp
      (hc.continuous.comp (pathRadius_smooth bb e).continuous)
  exact (isOpen_lt ht (continuous_const (y:=(1:ℝ)))).mem_nhds (x:=Y) hs

lemma pathSpin_smooth (bb : 1 < b-1) (e t : ℝ) (Y : DiskInput bb) :
    let hb : 1 < b := by linarith
    ‖diskMul hb (pathRadius bb e Y)‖ < 1 →
    ContDiffAt ℝ ∞ (pathSpin bb e t) Y := by
  intro hb hs
  let T := fun v => ContinuousLinearMap.id ℝ (DiskH hb) + diskMul hb v
  have ht : ContDiff ℝ ∞ T := by
    apply contDiff_const.add
    unfold diskMul
    exact contDiff_const.clm_comp (((strongMul hb).contDiff.comp
      (extendH hb).contDiff).clm_comp contDiff_const)
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (T (pathRadius bb e Y)) :=
    smooth_inverse_add _ hs
  have hv : ContDiffAt ℝ ∞ (fun p => spinInv hb (pathRadius bb e p)) Y :=
    hi.comp Y (ht.comp (pathRadius_smooth bb e)).contDiffAt
  exact (contDiffAt_const (c:=t)).smul ((hv.clm_apply (hv.clm_apply
    (hv.clm_apply (contDiffAt_const (c:=(horizontal hb).1))))).prodMk (contDiffAt_const (c:=(0 : DiskH hb))))

theorem pathSpin_apply (bb : 1 < b-1) (e t : ℝ) (Y : DiskInput bb) :
    let hb : 1 < b := by linarith
    ‖diskMul hb (pathRadius bb e Y)‖ < 1 →
    ∀ x ∈ closedRegion 2, vectorValue hb (pathSpin bb e t Y) x =
      (t / (1+ e * (deform (vectorValue hb (diskArgs bb Y).1) x).1)^3,0) := by
  intro hb hv x hx
  let b' := (horizontal hb).1
  let B := spinInv hb (pathRadius bb e Y)
  let r := 1 + diskValue hb (pathRadius bb e Y) x
  have hb' : diskValue hb b' x = 1 := congrArg Prod.fst (horizontal_apply hb hx)
  have hinv (v : DiskH hb) : r * diskValue hb (B v) x = diskValue hb v x :=
    spinInv_apply hb _ hv v x hx
  have he : r ^ 3 * diskValue hb (B (B (B b'))) x = 1 := by
    rw [pow_succ,pow_two,mul_assoc,mul_assoc,hinv,hinv,hinv,hb']
  have hd : t * diskValue hb (B (B (B b'))) x = t / r^3 := by
    rw [eq_div_iff (left_ne_zero_of_mul_eq_one he),mul_assoc,mul_comm _ (r^3),he,mul_one]
  have hc : diskValue hb (xCoord hb) x = x.1 :=
    (smooth_disk hb (contDiff_fst (E:=ℝ) (F:=ℝ))).choose_spec _ hx
  have hr : 1+ e * (deform (vectorValue hb (diskArgs bb Y).1) x).1 = r := by
    unfold diskValue at hc
    simp [r,pathRadius,diskValue,hc,deform,vectorValue,mul_add]
  rw [hr,← hd]
  change vectorValue hb (t • (B (B (B b')),0)) x = _
  simp [vectorValue,diskValue]

lemma pathSpin_deriv (bb : 1 < b-1) (e : ℝ) (Y V : DiskInput bb) :
    let hb : 1 < b := by linarith
    ∀ z w : motionGraph hb × ℝ,
    (diskArgs bb Y).1 = positionPart hb z →
    (diskArgs bb V).1 = positionPart hb w → w.2 = 0 →
    ‖diskMul hb (radiusShift hb (e,z))‖ < 1 →
    fderiv ℝ (pathSpin bb e z.2) Y V = fderiv ℝ (cubicSpin hb) (e,z) (0,w) := by
  intro hb z w hy hv hw hs
  have hs' : ‖diskMul hb (pathRadius bb e Y)‖ < 1 := by
    unfold pathRadius
    rw [hy]
    exact hs
  have d := ((pathSpin_smooth bb e z.2 Y hs').differentiableAt (by simp)).hasFDerivAt
  have d' := ((smooth_spin_at hb _ hs).differentiableAt (by simp)).hasFDerivAt
  have he : (fun t : ℝ => pathSpin bb e z.2 (Y + t • V)) =
      fun t : ℝ => cubicSpin hb ((e,z) + t • (0,w)) := by
    funext t
    have ht : (diskArgs bb (Y + t • V)).1 = positionPart hb (z + t • w) := by
      rw [map_add,map_smul,← hy,← hv]
      rfl
    simp only [pathSpin,pathRadius,ht,cubicSpin,radiusShift,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,hw]
  have hd := d.hasLineDerivAt V
  have hd' := d'.hasLineDerivAt (0,w)
  unfold HasLineDerivAt at hd hd'
  rw [he] at hd
  exact hd.unique hd'

theorem spin_remainder {ba : 1 < a-1} {bb : 1 < b-1} {h : b ≤ a}
    {X : XY → DiskInput ba} {Y : XY → DiskInput bb}
    (hx : ContDiffAt ℝ 1 X 0) (hy : ContDiffAt ℝ 2 Y 0)
    (he : lowerInput ba bb h ∘ X =ᶠ[𝓝 (0:XY)] Y) (e : ℝ) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ z w : motionGraph hb × ℝ,
    (diskArgs bb (Y 0)).1 = positionPart hb z →
    (diskArgs bb (jetLap Y)).1 = positionPart hb w → w.2 = 0 →
    ‖diskMul ha (pathRadius ba e (X 0))‖ < 1 →
    ‖diskMul hb (radiusShift hb (e,z))‖ < 1 →
    jetLap (pathSpin bb e z.2 ∘ Y) - fderiv ℝ (cubicSpin hb) (e,z) (0,w)
      ∈ range (lowerVector ha hb h) := by
  intro ha hb z w hz hw h0 hua hub
  rw [← pathSpin_deriv bb e _ _ z w hz hw h0 hub]
  have hb' : ‖diskMul hb (pathRadius bb e (lowerInput ba bb h (X 0)))‖ < 1 := by
    rw [show lowerInput ba bb h (X 0) = Y 0 from he.eq_of_nhds]
    unfold pathRadius
    rw [hz]
    exact hub
  refine jetLap_transfer (lowerInput ba bb h) (lowerVector ha hb h)
    (pathSpin ba e z.2) (pathSpin bb e z.2) hx hy
    ⟨pathSpin_smooth ba e z.2 _ hua,pathSpin_smooth bb e z.2 _ hb',?_⟩ he
  filter_upwards [pathRadius_near ba e _ hua,
    ((lowerInput ba bb h).continuous.tendsto _).eventually (pathRadius_near bb e _ hb')]
    with v hv hv'
  apply vectorValue_ext
  intro x hx'
  rw [lowerVector_value _ _ _ _ hx',pathSpin_apply _ _ _ _ hv' _ hx',
    pathSpin_apply _ _ _ _ hv _ hx']
  have hvv : (diskArgs bb (lowerInput ba bb h v)).1 =
      lowerVector ha hb h (diskArgs ba v).1 := rfl
  rw [hvv]
  simp only [deform,lowerVector_value _ _ _ _ hx']

theorem spin_shift_remainder (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hn : a ≤ 2*n) (e : ThinIndex) (U : XY → XY) (Y : XY → DiskInput bb) :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ u z w, ShiftJet ba hn e 1 U u → ContDiff ℝ 2 Y →
    (∀ v : XY, rad v ≤ 1/2 → ∀ x ∈ closedRegion 2,
      deform (vectorValue hb (diskArgs bb (Y v)).1) x = deform U (x+v)) →
    (∀ᶠ v in 𝓝 (0:XY), ∀ x, weightValue bb (diskArgs bb (Y v)).2 x = density (x+v)) →
    (diskArgs bb (Y 0)).1 = positionPart hb z →
    (diskArgs bb (jetLap Y)).1 = positionPart hb w → w.2 = 0 →
    ‖diskMul ha (radiusShift ha (e.val,u))‖ < 1 →
    ‖diskMul hb (radiusShift hb (e.val,z))‖ < 1 →
    jetLap (pathSpin bb e.val z.2 ∘ Y) - fderiv ℝ (cubicSpin hb) (e.val,z) (0,w)
      ∈ range (lowerVector ha hb h) := by
  intro ha hb u z w hu hy hv hd hz hw h0 hua hub
  obtain ⟨X,hX,hx,_,hp,hq⟩ := hu
  have he := lower_shift_path ba bb h U X Y hp hv (hq.mono fun _ q => q.2.1) hd
  refine spin_remainder hX.contDiffAt hy.contDiffAt he e.val z w hz hw h0 ?_ hub
  unfold pathRadius
  rw [hx]
  exact hua

end Dust.Spectral
