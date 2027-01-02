import Ring.ForceCommutator
noncomputable section
open Dust.Finite Dust.Clock Filter Topology
open scoped ContDiff
namespace Dust.Spectral
namespace ForceLevels
variable {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def dir (v : XY) (f : XY → E) (x : XY) := fderiv ℝ f x v

def lap (f : XY → E) := dir (1,0) (dir (1,0) f) + dir (0,1) (dir (0,1) f)

variable {n : ℕ} {f : XY → F} {g : XY → E} {j : V →L[ℝ] E} {l : W →L[ℝ] F}
    {A : XY → E →L[ℝ] F} {B : XY → V →L[ℝ] W}

lemma dir_cd (v : XY) (h : ContDiffAt ℝ (↑(n+1 : ℕ)) f 0) :
    ContDiffAt ℝ n (dir v f) 0 :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

lemma near_diff (h : ContDiffAt ℝ (↑(n+1 : ℕ)) f 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x :=
  (h.of_le (m := 1) (by simp)).eventually (by simp) |>.mono fun _ hx =>
    hx.differentiableAt one_ne_zero

def Lift (j : V →L[ℝ] E) (n : ℕ) (g : XY → E) : Prop :=
  ∃ r : XY → V, ContDiffAt ℝ n r 0 ∧ ∀ᶠ p in 𝓝 0, g p = j (r p)

def Rem (l : W →L[ℝ] F) (A : XY → E →L[ℝ] F) (n : ℕ) (f : XY → F) (g : XY → E) : Prop :=
  Lift l n (fun p => f p - A p (g p))

lemma Lift.dir_step (h : Lift j (n+1) g) (v : XY) : Lift j n (dir v g) := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨dir v r,dir_cd v hr,?_⟩
  have he' : g =ᶠ[𝓝 0] j ∘ r := he
  filter_upwards [he'.eventuallyEq_nhds,near_diff hr] with p hp hd
  unfold dir
  rw [hp.fderiv_eq (𝕜 := ℝ),(j.hasFDerivAt.comp p hd.hasFDerivAt).fderiv]
  rfl

lemma Rem.dir_step (h : Rem l A (n+1) f g) (hg : Lift j n g)
    (ha : ContDiffAt ℝ (↑(n+1 : ℕ)) A 0) (hb : ContDiffAt ℝ (↑(n+1 : ℕ)) B 0)
    (hc : ∀ᶠ p in 𝓝 0, ∀ u, A p (j u) = l (B p u))
    (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f 0) (hd : ContDiffAt ℝ (↑(n+1 : ℕ)) g 0)
    (v : XY) : Rem l A n (dir v f) (dir v g) := by
  obtain ⟨r,hr,he⟩ := Lift.dir_step h v
  obtain ⟨u,hu,eu⟩ := hg
  refine ⟨fun p => r p + dir v B p (u p),hr.add ((dir_cd v hb).clm_apply hu),?_⟩
  filter_upwards [he,eu,hc.eventually_nhds,near_diff ha,near_diff hb,near_diff hf,near_diff hd]
    with p hp ep cp da db df dg
  have eq : (fun x => A x (j (u p))) =ᶠ[𝓝 p] l ∘ (fun x => B x (u p)) :=
    cp.mono fun _ hx => hx _
  have h₁ := da.hasFDerivAt.clm_apply (hasFDerivAt_const (j (u p)) p)
  have h₂ := l.hasFDerivAt.comp p (db.hasFDerivAt.clm_apply (hasFDerivAt_const (u p) p))
  have h₃ := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq eq)) v
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add] at h₃
  unfold dir at *
  change fderiv ℝ (f - fun y => A y (g y)) p v = _ at hp
  rw [(df.hasFDerivAt.sub (da.hasFDerivAt.clm_apply dg.hasFDerivAt)).fderiv] at hp
  simp only [sub_apply,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ep] at hp
  rw [map_add,← hp,← h₃]
  abel


lemma Rem.add {u : XY → F} {w : XY → E} (h : Rem l A n f g) (k : Rem l A n u w) :
    Rem l A n (f+u) (g+w) := by
  obtain ⟨r,hr,er⟩ := h
  obtain ⟨s,hs,es⟩ := k
  refine ⟨r+s,hr.add hs,?_⟩
  filter_upwards [er,es] with p hp hq
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,map_add,map_add,← hp,← hq]
  abel

lemma Lift.add {u : XY → E} (h : Lift j n g) (k : Lift j n u) : Lift j n (g+u) := by
  obtain ⟨r,hr,er⟩ := h
  obtain ⟨s,hs,es⟩ := k
  refine ⟨r+s,hr.add hs,?_⟩
  filter_upwards [er,es] with p hp hq
  rw [Pi.add_apply,Pi.add_apply,map_add,hp,hq]

lemma lap_cd (h : ContDiffAt ℝ (↑(n+2 : ℕ)) f 0) : ContDiffAt ℝ n (lap f) 0 :=
  (dir_cd _ (dir_cd _ h)).add (dir_cd _ (dir_cd _ h))

lemma lift_lap (h : Lift j (n+2) g) : Lift j n (lap g) :=
  ((h.dir_step _).dir_step _).add ((h.dir_step _).dir_step _)


/-- The two derivatives in a Laplacian use just one derivative of the lifted input.
Each mixed term has a factor differentiated on the operator side. -/
theorem chain (k : ℕ)
    (ha : ContDiffAt ℝ (↑(2*k+1 : ℕ)) A 0) (hb : ContDiffAt ℝ (↑(2*k+1 : ℕ)) B 0)
    (hc : ∀ᶠ p in 𝓝 0, ∀ u, A p (j u) = l (B p u))
    (hf : ContDiffAt ℝ (↑(2*k+2 : ℕ)) f 0) (hd : ContDiffAt ℝ (↑(2*k+2 : ℕ)) g 0)
    (hg : Lift j (2*k+1) g)
    (he : ∀ v, Rem l A (2*k+1) (dir v f) (dir v g)) :
    Rem l A 0 (lap^[k+1] f) (lap^[k+1] g) := by
  induction k generalizing f g with
  | zero =>
    have H (v : XY) := (he v).dir_step (hg.dir_step v) ha hb hc (dir_cd v hf) (dir_cd v hd) v
    exact (H (1,0)).add (H (0,1))
  | succ k ih =>
    rw [Nat.mul_succ] at ha hb hf hd hg he
    have H (v : XY) := (he v).dir_step (hg.dir_step v) ha hb hc (dir_cd v hf) (dir_cd v hd) v
    have R : Rem l A (2*k+2) (lap f) (lap g) := (H (1,0)).add (H (0,1))
    have ha' := ha.of_le (m := ↑(2*k+2 : ℕ)) (by simp)
    have hb' := hb.of_le (m := ↑(2*k+2 : ℕ)) (by simp)
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (f := lap) (x := g)]
    exact ih (ha'.of_le (by exact_mod_cast (show 2*k+1 ≤ 2*k+2 by omega))) (hb'.of_le (by exact_mod_cast (show 2*k+1 ≤ 2*k+2 by omega))) (lap_cd hf) (lap_cd hd)
      (lift_lap hg) (R.dir_step (lift_lap hg) ha' hb' hc (lap_cd hf) (lap_cd hd))


lemma dir_read {r : XY → ℝ} (v x : XY) (L : F →L[ℝ] ℝ)
    (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f 0)
    (he : ∀ᶠ p in 𝓝 0, L (f p) = r (x+p)) :
    ∀ᶠ p in 𝓝 0, L (dir v f p) = labelDir v r (x+p) := by
  have eq : L ∘ f =ᶠ[𝓝 0] (fun p => r (x+p)) := he
  filter_upwards [eq.eventuallyEq_nhds,near_diff hf] with p ep hp
  have ht := (L.hasFDerivAt.comp p hp.hasFDerivAt).congr_of_eventuallyEq ep.symm
  have ha := (hasFDerivAt_id (𝕜 := ℝ) (x+p)).const_add (-x)
  have htx27 : HasFDerivAt (fun p => r (x+p)) (L.comp (fderiv ℝ f p)) (-x + (x+p)) := by simpa using ht
  have hu := htx27.comp (x+p) ha
  simp only [Function.comp_def,add_neg_cancel_left,ContinuousLinearMap.comp_id] at hu
  unfold labelDir
  rw [hu.fderiv]
  rfl

lemma lap_read {r : XY → ℝ} (k : ℕ) (x : XY) (L : F →L[ℝ] ℝ)
    (hf : ContDiffAt ℝ (↑(2*k : ℕ)) f 0)
    (he : ∀ᶠ p in 𝓝 0, L (f p) = r (x+p)) :
    L (lap^[k] f 0) = labelLap^[k] r x := by
  induction k generalizing f r with
  | zero => simpa using he.self_of_nhds
  | succ k ih =>
    rw [Nat.mul_succ] at hf
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (f := labelLap)]
    apply ih (lap_cd hf)
    have H (v : XY) := dir_read v x L (dir_cd v hf) (dir_read v x L hf he)
    filter_upwards [H (1,0),H (0,1)] with p h₁ h₂
    rw [lap,Pi.add_apply,map_add,h₁,h₂,labelLap]


variable {a b : ℝ} {ha : 1 < a} {hb : 1 < b} {h : b ≤ a}
    {D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)} {U G : XY → XY}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000

/-- Translation data for the force on unrestricted inputs. The two Banach spaces
may include positions, velocities and the compactly supported weight. -/
structure Translation (l : W →L[ℝ] F) (ev : XY → F →L[ℝ] XY)
    (G : XY → XY) (k : ℕ) (T : F) where
  Low : Type
  High : Type
  [nl : NormedAddCommGroup Low]
  [vl : NormedSpace ℝ Low]
  [nh : NormedAddCommGroup High]
  [vh : NormedSpace ℝ High]
  inc : High →L[ℝ] Low
  input : XY → Low
  output : XY → F
  weak : XY → Low →L[ℝ] F
  strong : XY → High →L[ℝ] W
  dWeak : ContDiffAt ℝ (↑(2*k+1 : ℕ)) weak 0
  dStrong : ContDiffAt ℝ (↑(2*k+1 : ℕ)) strong 0
  compatible : ∀ᶠ p in 𝓝 0, ∀ u, weak p (inc u) = l (strong p u)
  dOutput : ContDiffAt ℝ (↑(2*k+2 : ℕ)) output 0
  dInput : ContDiffAt ℝ (↑(2*k+2 : ℕ)) input 0
  gain : Lift inc (2*k+1) input
  first : ∀ᶠ p in 𝓝 0, ∀ v, dir v output p = weak p (dir v input p)
  read : ∀ x, rad x < 2 → ∀ᶠ p in 𝓝 0, ev x (output p) = G (x+p)
  principal : ∃ C, weak 0 (lap^[k+1] input 0) - T = l C

attribute [local instance] Translation.nl Translation.vl Translation.nh Translation.vh

theorem Translation.remainder {ev : XY → F →L[ℝ] XY} {k : ℕ} {T : F} (d : Translation l ev G k T) :
    ∃ R : W, ∀ x, rad x < 2 →
      labelPair (k+1) G x - ev x T = ev x (l R) := by
  have he (v : XY) : Rem l d.weak (2*k+1) (dir v d.output)
      (dir v d.input) := by
    refine ⟨fun _ => 0,contDiffAt_const,?_⟩
    filter_upwards [d.first] with p hp
    rw [hp,sub_self,map_zero]
  obtain ⟨r,_,hr⟩ := chain k d.dWeak d.dStrong d.compatible d.dOutput d.dInput d.gain he
  obtain ⟨C,hC⟩ := d.principal
  have eq : lap^[k+1] d.output 0 - T = l (r 0 + C) := by
    rw [map_add,← hr.self_of_nhds,← hC]
    exact (sub_add_sub_cancel _ _ _).symm
  refine ⟨r 0 + C,?_⟩
  intro x hx
  have ht : ContDiffAt ℝ (↑(2*(k+1) : ℕ)) d.output 0 := by rw [Nat.mul_succ]; exact d.dOutput
  have hu : ev x (lap^[k+1] d.output 0) = labelPair (k+1) G x := by
    apply Prod.ext
    · exact lap_read (r := fun q => (G q).1) (k+1) x
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ev x)) ht
        ((d.read x hx).mono fun _ hp => congrArg Prod.fst hp)
    · exact lap_read (r := fun q => (G q).2) (k+1) x
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ev x)) ht
        ((d.read x hx).mono fun _ hp => congrArg Prod.snd hp)
  rw [← hu,← map_sub,eq]

def HasTranslations (ha : 1 < a) (hb : 1 < b) (h : b ≤ a)
    (D : (motionGraph hb × ℝ) →L[ℝ] (DiskOutput hb × ℝ)) (U G : XY → XY) : Prop :=
  ∀ k : ℕ, MotionOrder (b+2*(k+1 : ℕ)) U → ∀ w, LapState hb (k+1) U w →
    Nonempty (Translation (lowerVector ha hb h) (vectorAtPoint hb) G k (diskResult hb (D w).1 - clockTimes hb w.1.val.2))

theorem HasTranslations.commutator (d : HasTranslations ha hb h D U G) :
    ForceCommutator ha hb D U G := by
  intro k hk ho w hw
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨R,hR⟩ := (d k ho w hw).some.remainder
    refine ⟨R,fun x hx => (hR x hx).trans ?_⟩
    exact lowerVector_value ha hb h R ((arc_disk (x:=x) (r:=2) (by norm_num)).mpr hx.le)


/-- Split the highest translation derivative into the graph variation and a
smoother input (e.g. the weight and the speed commutator). -/
theorem principal_of_split {k : ℕ} {t : F} {z : E}
    (hc : ∀ᶠ p in 𝓝 0, ∀ u, A p (j u) = l (B p u))
    (hz : A 0 z = t) (hs : ∃ v, lap^[k+1] g 0 = z + j v) :
    ∃ C, A 0 (lap^[k+1] g 0) - t = l C := by
  obtain ⟨v,hv⟩ := hs
  exact ⟨B 0 v,by rw [hv,map_add,hz,hc.self_of_nhds v,add_sub_cancel_left]⟩

theorem both {s : ℝ} {hs : 1 < s} {m : a ≤ s}
    {N : (motionGraph ha × ℝ) →L[ℝ] (DiskOutput ha × ℝ)}
    (d : HasTranslations ha hb h D U G) (e : HasTranslations hs ha m N U G) :
    ForceCommutator ha hb D U G ∧ ForceCommutator hs ha N U G :=
  ⟨d.commutator,e.commutator⟩

end ForceLevels
end Dust.Spectral
