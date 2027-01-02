import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Cooperative mode exclusion for the cylinder linearization (ring.tex, "Only translation
survives"). All derivatives are with respect to the ordinary radius, not log radius. -/

namespace Dust.Modes

open Set

/-- A scalar component that cannot decrease while negative cannot cross below zero.
Take the last nonnegative point before the alleged crossing and apply the MVT. -/
theorem nonnegative_of_barrier {a b : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Icc a b)) (hd : DifferentiableOn ℝ h (Ioo a b))
    (ha : 0 ≤ h a)
    (barrier : ∀ x ∈ Ioo a b, h x < 0 → 0 ≤ deriv h x) :
    ∀ x ∈ Icc a b, 0 ≤ h x := by
  intro x hx
  by_contra! hneg
  have closed : IsClosed {y ∈ Icc a x | 0 ≤ h y} :=
    isClosed_Icc.isClosed_le continuousOn_const (hc.mono (Icc_subset_Icc_right hx.2))
  obtain ⟨y, ⟨⟨hay, hyx⟩, hy⟩, last⟩ :=
    (isCompact_Icc.of_isClosed_subset closed (sep_subset _ _)).exists_isGreatest
      ⟨a, ⟨le_rfl, hx.1⟩, ha⟩
  have lt : y < x := hyx.lt_of_ne (by rintro rfl; exact hneg.not_ge hy)
  obtain ⟨z, hz, slope⟩ := exists_deriv_eq_slope h lt
    (hc.mono (Icc_subset_Icc hay hx.2)) (hd.mono (Ioo_subset_Ioo hay hx.2))
  have hz' : h z < 0 := lt_of_not_ge fun hpos =>
    hz.1.not_ge (last ⟨⟨hay.trans hz.1.le, hz.2.le⟩, hpos⟩)
  have hn := barrier z (Ioo_subset_Ioo hay hx.2 hz) hz'
  rw [slope] at hn
  exact (div_neg_of_neg_of_pos (sub_neg.mpr (hneg.trans_le hy)) (sub_pos.mpr lt)).not_ge hn

/-- The first component stays positive up to the outer edge. This argument allows
the second component to be zero throughout the initial flat core, as for n = 2. -/
theorem positive_pair {a b : ℝ} {g h : ℝ → ℝ}
    (gc : ContinuousOn g (Icc a b)) (gd : DifferentiableOn ℝ g (Ioo a b))
    (hc : ContinuousOn h (Icc a b)) (hd : DifferentiableOn ℝ h (Ioo a b))
    (ga : 0 < g a) (ha : 0 ≤ h a)
    (gb : ∀ x ∈ Ioo a b, 0 < g x → 0 ≤ h x → 0 ≤ deriv g x)
    (hb : ∀ x ∈ Ioo a b, 0 < g x → h x < 0 → 0 ≤ deriv h x) :
    ∀ x ∈ Icc a b, 0 < g x ∧ 0 ≤ h x := by
  have pos : ∀ x ∈ Icc a b, 0 < g x := by
    intro x hx
    by_contra! bad
    have closed : IsClosed {y ∈ Icc a b | g y ≤ 0} :=
      isClosed_Icc.isClosed_le gc continuousOn_const
    obtain ⟨y, ⟨⟨hay, hyb⟩, hy⟩, first⟩ :=
      (isCompact_Icc.of_isClosed_subset closed (sep_subset _ _)).exists_isLeast ⟨x, hx, bad⟩
    have lt : a < y := hay.lt_of_ne (by rintro rfl; exact ga.not_ge hy)
    have gp : ∀ z ∈ Ioo a y, 0 < g z := fun z hz =>
      lt_of_not_ge fun hneg => hz.2.not_ge (first ⟨⟨hz.1.le, hz.2.le.trans hyb⟩, hneg⟩)
    have sub : Ioo a y ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hyb
    have hp := nonnegative_of_barrier (hc.mono (Icc_subset_Icc_right hyb)) (hd.mono sub)
      ha fun z hz => hb z (sub hz) (gp z hz)
    obtain ⟨z, hz, slope⟩ := exists_deriv_eq_slope g lt
      (gc.mono (Icc_subset_Icc_right hyb)) (gd.mono sub)
    have hn := gb z (sub hz) (gp z hz) (hp z (Ioo_subset_Icc_self hz))
    rw [slope] at hn
    exact (div_neg_of_neg_of_pos (sub_neg.mpr (hy.trans_lt ga)) (sub_pos.mpr lt)).not_ge hn
  exact fun x hx => ⟨pos x hx, nonnegative_of_barrier hc hd ha
    (fun y hy => hb y hy (pos y (Ioo_subset_Icc_self hy))) x hx⟩

/-- The radial system and flat-core normalization imply a strictly positive
boundary residual for every real frequency n ≥ 2. -/
theorem matching_residual_pos {a n : ℝ} {g h α : ℝ → ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hn : 2 ≤ n)
    (gc : ContinuousOn g (Icc a 1)) (gd : DifferentiableOn ℝ g (Ioo a 1))
    (hc : ContinuousOn h (Icc a 1)) (hd : DifferentiableOn ℝ h (Ioo a 1))
    (ga : 0 < g a) (hcore : h a = (n - 2) * g a)
    (bounds : ∀ x ∈ Ioo a 1, α x ∈ Icc (0 : ℝ) 2)
    (dg : ∀ x ∈ Ioo a 1, x * deriv g x =
      (2 - α x) * g x + ((α x + n^2 - 4) / (n^2 - 2)) * h x)
    (dh : ∀ x ∈ Ioo a 1, x * deriv h x =
      (n^2 - 2 - α x) * g x - (α x + 2) * h x) :
    0 < (n^2 - 2) * g 1 + (n - 2) * h 1 := by
  have hn' : 4 ≤ n^2 := by nlinarith
  have hk : 0 < n^2 - 2 := by linarith
  have hp : 0 ≤ h a := hcore.symm ▸ mul_nonneg (sub_nonneg.mpr hn) ga.le
  have gb : ∀ x ∈ Ioo a 1, 0 < g x → 0 ≤ h x → 0 ≤ deriv g x := by
    intro x hx gx hx'
    apply nonneg_of_mul_nonneg_right _ (ha.trans hx.1)
    rw [dg x hx]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (bounds x hx).2) gx.le)
      (mul_nonneg (div_nonneg (by linarith [(bounds x hx).1]) hk.le) hx')
  have hb : ∀ x ∈ Ioo a 1, 0 < g x → h x < 0 → 0 ≤ deriv h x := by
    intro x hx gx hx'
    apply nonneg_of_mul_nonneg_right _ (ha.trans hx.1)
    rw [dh x hx]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith [(bounds x hx).1])
      hx'.le).trans (mul_nonneg (by linarith [(bounds x hx).2]) gx.le))
  obtain ⟨g1, h1⟩ := positive_pair gc gd hc hd ga hp gb hb 1 ⟨ha1, le_rfl⟩
  exact add_pos_of_pos_of_nonneg (mul_pos hk g1) (mul_nonneg (sub_nonneg.mpr hn) h1)

/-- The singular branch in a flat core vanishes if the corresponding mode
combination is bounded. Its energy r q² is nonincreasing and tends to zero.
No assumptions on the values or derivatives at r = 0 are needed. -/
theorem singular_branch_zero {a n : ℝ} {q : ℝ → ℝ}
    (ha : 0 < a) (hn : 2 ≤ n)
    (qc : ContinuousOn q (Ioc 0 a)) (qd : DifferentiableOn ℝ q (Ioo 0 a))
    (bounded : ∃ M : ℝ, ∀ r ∈ Ioc 0 a, (q r)^2 ≤ M)
    (eqn : ∀ r ∈ Ioo 0 a, r * deriv q r = -(n + 2) * q r) :
    q a = 0 := by
  let E := fun x : ℝ => x * (q x * q x)
  have anti : AntitoneOn E (Ioc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (continuousOn_id.mul (qc.mul qc))
    · rw [interior_Ioc]
      exact differentiableOn_id.mul (qd.mul qd)
    · rw [interior_Ioc]
      intro x hx
      have d := (qd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
      have dE : HasDerivAt E (1 * (q x * q x) +
          x * (deriv q x * q x + q x * deriv q x)) x :=
        (hasDerivAt_id' x).mul (d.mul d)
      change deriv E x ≤ 0
      rw [dE.deriv]
      linarith only [mul_nonneg (show 0 ≤ 2 * n + 3 by linarith) (sq_nonneg (q x)),
        congrArg (fun t => t * q x) (eqn x hx)]
  by_contra hne
  have epos : 0 < E a := mul_pos ha (mul_self_pos.mpr hne)
  obtain ⟨M, hM⟩ := bounded
  have hmp := (sq_pos_of_ne_zero hne).trans_le (hM a ⟨ha, le_rfl⟩)
  obtain ⟨x, hx, hlt⟩ := exists_between (lt_min ha (div_pos epos hmp))
  have hxa : x ∈ Ioc 0 a := ⟨hx, (lt_min_iff.mp hlt).1.le⟩
  have lt := (lt_div_iff₀ hmp).mp (lt_min_iff.mp hlt).2
  have le := anti hxa ⟨ha, le_rfl⟩ hxa.2
  exact lt.not_ge (le.trans (mul_le_mul_of_nonneg_left (by simpa only [sq] using hM x hxa) hx.le))

/-- Derive the matching ratio from the constant coefficient core system. -/
theorem flat_core_ratio {a n : ℝ} {g h : ℝ → ℝ}
    (ha : 0 < a) (hn : 2 ≤ n)
    (gc : ContinuousOn g (Ioc 0 a)) (gd : DifferentiableOn ℝ g (Ioo 0 a))
    (hc : ContinuousOn h (Ioc 0 a)) (hd : DifferentiableOn ℝ h (Ioo 0 a))
    (bounded : ∃ M : ℝ, ∀ r ∈ Ioc 0 a, (h r - (n-2) * g r)^2 ≤ M)
    (dg : ∀ x ∈ Ioo 0 a, x * deriv g x = h x)
    (dh : ∀ x ∈ Ioo 0 a, x * deriv h x = (n^2 - 4) * g x - 4 * h x) :
    h a = (n - 2) * g a := by
  apply sub_eq_zero.mp
  refine singular_branch_zero (q := fun x => h x - (n - 2) * g x) ha hn (hc.sub (continuousOn_const.mul gc))
    (hd.sub (gd.const_mul (n - 2))) bounded ?_
  intro x hx
  have dx := (gd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have dy := (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  rw [(dy.fun_sub (dx.const_mul (n - 2))).deriv]
  linarith only [dh x hx, congrArg (fun t => (n-2)*t) (dg x hx)]

/-- Kernel boundary matching forces both initial data to vanish. -/
theorem matching_zero {a n : ℝ} {g h α : ℝ → ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hn : 2 ≤ n)
    (gc : ContinuousOn g (Icc a 1)) (gd : DifferentiableOn ℝ g (Ioo a 1))
    (hc : ContinuousOn h (Icc a 1)) (hd : DifferentiableOn ℝ h (Ioo a 1))
    (hcore : h a = (n - 2) * g a)
    (bounds : ∀ x ∈ Ioo a 1, α x ∈ Icc (0 : ℝ) 2)
    (dg : ∀ x ∈ Ioo a 1, x * deriv g x =
      (2 - α x) * g x + ((α x + n^2 - 4) / (n^2 - 2)) * h x)
    (dh : ∀ x ∈ Ioo a 1, x * deriv h x =
      (n^2 - 2 - α x) * g x - (α x + 2) * h x)
    (matchBC : (n^2 - 2) * g 1 + (n - 2) * h 1 = 0) :
    g a = 0 ∧ h a = 0 := by
  suffices ga : g a = 0 from ⟨ga, by rw [hcore, ga, mul_zero]⟩
  rcases lt_trichotomy (g a) 0 with neg|zero|pos
  · have hp := matching_residual_pos ha ha1 hn gc.neg gd.neg hc.neg hd.neg
      (neg_pos.mpr neg) (by simp [hcore]) bounds
      (by intro x hx; simp only [deriv.neg, Pi.neg_apply]; linarith only [dg x hx])
      (by intro x hx; simp only [deriv.neg, Pi.neg_apply]; linarith only [dh x hx])
    simp only [Pi.neg_apply] at hp
    linarith
  · exact zero
  · exact ((matching_residual_pos ha ha1 hn gc gd hc hd pos hcore bounds dg dh).ne'
      matchBC).elim

private theorem row_bound {r a A B x y z L : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (ab : |A| ≤ L) (bb : |B| ≤ L) (eqn : r * z = A*x + B*y) :
    |z| ≤ (2*L/a) * max |x| |y| := by
  have hl := (abs_nonneg A).trans ab
  have hr' := ha.trans_le hr
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  calc
    _ ≤ |r * z| := by rw [abs_mul, abs_of_pos hr', mul_comm]; gcongr
    _ ≤ |A*x| + |B*y| := by rw [eqn]; apply abs_add_le
    _ ≤ L * max |x| |y| + L * max |x| |y| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ab (le_max_left _ _) (abs_nonneg _) hl)
        (mul_le_mul bb (le_max_right _ _) (abs_nonneg _) hl)
    _ = _ := by ring

/-- Uniqueness in the nonsingular outer annulus, by Grönwall in the pair sup norm. -/
theorem zero_outer {a n : ℝ} {g h α : ℝ → ℝ}
    (ha : 0 < a) (hn : 2 ≤ n)
    (gc : ContinuousOn g (Icc a 1)) (gd : ∀ x ∈ Ico a 1, DifferentiableAt ℝ g x)
    (hc : ContinuousOn h (Icc a 1)) (hd : ∀ x ∈ Ico a 1, DifferentiableAt ℝ h x)
    (gz : g a = 0) (hz : h a = 0)
    (bounds : ∀ x ∈ Ico a 1, α x ∈ Icc (0 : ℝ) 2)
    (dg : ∀ x ∈ Ico a 1, x * deriv g x =
      (2 - α x) * g x + ((α x + n^2 - 4) / (n^2 - 2)) * h x)
    (dh : ∀ x ∈ Ico a 1, x * deriv h x =
      (n^2 - 2 - α x) * g x - (α x + 2) * h x) :
    ∀ x ∈ Icc a 1, g x = 0 ∧ h x = 0 := by
  have hn' : 4 ≤ n^2 := by nlinarith
  have hk : 0 < n^2 - 2 := by linarith
  let P := fun x => (g x, h x)
  let V := fun x => (deriv g x, deriv h x)
  have d : ∀ x ∈ Ico a 1, HasDerivWithinAt P (V x) (Ici x) x := by
    intro x hx
    exact ((gd x hx).hasDerivAt.prodMk (hd x hx).hasDerivAt).hasDerivWithinAt
  have bound : ∀ x ∈ Ico a 1, ‖V x‖ ≤ 2 * n^2 / a * ‖P x‖ := by
    intro x hx
    obtain ⟨al, au⟩ := bounds x hx
    simp only [P, V, Prod.norm_def, Real.norm_eq_abs]
    apply max_le
    · have frac : |(α x + n^2 - 4) / (n^2 - 2)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (by linarith) hk.le), div_le_iff₀ hk]
        linarith
      exact row_bound ha hx.1 (abs_le.mpr ⟨by linarith, by linarith⟩)
        (frac.trans (by linarith)) (dg x hx)
    · refine row_bound (A := n^2 - 2 - α x) (B := -(α x + 2)) ha hx.1
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
      linarith only [dh x hx]
  have z := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (gc.prodMk hc) d (by simp [gz, hz]) bound
  intro x hx
  exact Prod.mk.inj (z x hx)

/-- Every bounded matched mode of frequency at least two vanishes on the entire
punctured disk. Boundedness is needed only for the singular linear combination
and only in the core. There is no prescribed sign or normalization. -/
theorem higher_mode_zero {a₀ n : ℝ} {g h α : ℝ → ℝ}
    (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) (hn : 2 ≤ n)
    (gc : ContinuousOn g (Ioc 0 1)) (gd : DifferentiableOn ℝ g (Ioo 0 1))
    (hc : ContinuousOn h (Ioc 0 1)) (hd : DifferentiableOn ℝ h (Ioo 0 1))
    (bounded : ∃ M : ℝ, ∀ r ∈ Ioc 0 a₀, (h r - (n-2) * g r)^2 ≤ M)
    (flat : ∀ x ∈ Ioo 0 a₀, α x = 2)
    (bounds : ∀ x ∈ Ioo 0 1, α x ∈ Icc (0 : ℝ) 2)
    (dg : ∀ x ∈ Ioo 0 1, x * deriv g x =
      (2 - α x) * g x + ((α x + n^2 - 4) / (n^2 - 2)) * h x)
    (dh : ∀ x ∈ Ioo 0 1, x * deriv h x =
      (n^2 - 2 - α x) * g x - (α x + 2) * h x)
    (matchBC : (n^2 - 2) * g 1 + (n - 2) * h 1 = 0) :
    ∀ x ∈ Ioc 0 1, g x = 0 ∧ h x = 0 := by
  intro x hx
  let a := min x a₀
  have ha : 0 < a := lt_min hx.1 ha₀
  have haa : a ≤ a₀ := min_le_right _ _
  have ha1 := haa.trans ha₁
  have co : Ioc 0 a ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ha1
  have ci : Ioo 0 a ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl ha1
  have ic : Icc a 1 ⊆ Ioc 0 1 := fun _ hw => ⟨ha.trans_le hw.1, hw.2⟩
  have ii : Ioo a 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo ha.le le_rfl
  have io : Ico a 1 ⊆ Ioo 0 1 := fun _ hw => ⟨ha.trans_le hw.1, hw.2⟩
  have ratio : h a = (n-2) * g a := by
    apply flat_core_ratio ha hn (gc.mono co) (gd.mono ci) (hc.mono co) (hd.mono ci)
    · obtain ⟨M, hm⟩ := bounded
      exact ⟨M, fun r hr => hm r (Ioc_subset_Ioc_right haa hr)⟩
    · intro r hr
      have hk : n^2 - 2 ≠ 0 := by nlinarith
      rw [dg r (ci hr), flat r (Ioo_subset_Ioo le_rfl haa hr),
        show 2 + n^2 - 4 = n^2 - 2 by ring, div_self hk]
      ring
    · intro r hr
      rw [dh r (ci hr), flat r (Ioo_subset_Ioo le_rfl haa hr)]
      ring
  obtain ⟨gz, hz⟩ := matching_zero ha ha1 hn (gc.mono ic) (gd.mono ii)
    (hc.mono ic) (hd.mono ii) ratio (fun r hr => bounds r (ii hr))
    (fun r hr => dg r (ii hr)) (fun r hr => dh r (ii hr)) matchBC
  exact zero_outer ha hn (gc.mono ic)
    (fun _ hr => gd.differentiableAt (isOpen_Ioo.mem_nhds (io hr)))
    (hc.mono ic) (fun _ hr => hd.differentiableAt (isOpen_Ioo.mem_nhds (io hr)))
    gz hz (fun r hr => bounds r (io hr)) (fun r hr => dg r (io hr))
    (fun r hr => dh r (io hr)) x ⟨min_le_left _ _, hx.2⟩

/-- At n = 1 the sum q = g + h has zero endpoint value. Its weighted
energy r⁶ q² is nondecreasing, hence q vanishes throughout. -/
theorem first_mode_sum_zero {q α : ℝ → ℝ}
    (qc : ContinuousOn q (Ioc 0 1)) (qd : DifferentiableOn ℝ q (Ioo 0 1))
    (bounds : ∀ x ∈ Ioo 0 1, α x ≤ 2)
    (eqn : ∀ x ∈ Ioo 0 1, x * deriv q x = (1 - 2 * α x) * q x)
    (bc : q 1 = 0) :
    ∀ x ∈ Ioc 0 1, q x = 0 := by
  let E := fun x : ℝ => x^6 * (q x * q x)
  have mono : MonotoneOn E (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      ((continuousOn_id.pow 6).mul (qc.mul qc))
    · rw [interior_Ioc]
      exact (differentiableOn_id.pow 6).mul (qd.mul qd)
    · rw [interior_Ioc]
      intro x hx
      have d := (qd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
      have dE : HasDerivAt E (6 * x^5 * (q x * q x) +
          x^6 * (deriv q x * q x + q x * deriv q x)) x := by
        simpa [E] using (((hasDerivAt_id' x).fun_pow 6).fun_mul (d.fun_mul d))
      change 0 ≤ deriv E x
      rw [dE.deriv]
      have pos := mul_nonneg (mul_nonneg (pow_nonneg hx.1.le 5)
        (sub_nonneg.mpr (bounds x hx))) (sq_nonneg (q x))
      linarith only [pos, congrArg (fun t => x^5 * t * q x) (eqn x hx)]
  intro x hx
  by_contra nz
  have p : 0 < E x := mul_pos (pow_pos hx.1 6) (mul_self_pos.mpr nz)
  have z : E 1 = 0 := by simp [E, bc]
  exact p.not_ge ((mono hx ⟨one_pos, le_rfl⟩ hx.2).trans_eq z)

/-- The n = 1 matched solution is a translation, expressed as r g = const
and h = -g. No core data are required for this mode. -/
theorem first_mode_translation {g h α : ℝ → ℝ}
    (gc : ContinuousOn g (Ioc 0 1)) (gd : DifferentiableOn ℝ g (Ioo 0 1))
    (hc : ContinuousOn h (Ioc 0 1)) (hd : DifferentiableOn ℝ h (Ioo 0 1))
    (bounds : ∀ x ∈ Ioo 0 1, α x ≤ 2)
    (dg : ∀ x ∈ Ioo 0 1, x * deriv g x =
      (2 - α x) * g x + (3 - α x) * h x)
    (dh : ∀ x ∈ Ioo 0 1, x * deriv h x =
      (-1 - α x) * g x - (α x + 2) * h x)
    (matchBC : g 1 + h 1 = 0) :
    ∀ x ∈ Ioc 0 1, x * g x = g 1 ∧ h x = -g x := by
  have sum : ∀ x ∈ Ioc 0 1, g x + h x = 0 := by
    apply first_mode_sum_zero (gc.add hc) (gd.add hd) bounds _ matchBC
    intro x hx
    have dx := (gd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have dy := (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    rw [(dx.add dy).deriv, Pi.add_apply]
    linarith only [dg x hx, dh x hx]
  intro x hx
  refine ⟨?_, by linarith only [sum x hx]⟩
  rcases hx.2.eq_or_lt with rfl | lt
  · simp
  obtain ⟨r, hr, slope⟩ := exists_deriv_eq_slope (fun t => t * g t) lt
    ((continuousOn_id.mul gc).mono (fun _ hy => ⟨hx.1.trans_le hy.1, hy.2⟩))
    ((differentiableOn_id.mul gd).mono (Ioo_subset_Ioo hx.1.le le_rfl))
  have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hr.1, hr.2⟩
  have d := (gd.differentiableAt (isOpen_Ioo.mem_nhds hr')).hasDerivAt
  have dz : deriv (fun t => t * g t) r = 0 := by
    rw [((hasDerivAt_id' r).fun_mul d).deriv]
    linarith only [dg r hr', congrArg (fun t => (3 - α r) * t)
      (sum r (Ioo_subset_Ioc_self hr'))]
  have e := (div_eq_zero_iff.mp (slope.symm.trans dz)).resolve_right (sub_ne_zero.mpr lt.ne')
  linarith only [e]

/-- Physical displacement form of the kernel result for all positive integer
modes. The radial and tangential components are (c,-c) for n = 1, and
both vanish at every higher frequency. -/
theorem only_translation {a₀ : ℝ} {n : ℕ} {f d g h α : ℝ → ℝ}
    (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) (hn : 1 ≤ n)
    (gc : ContinuousOn g (Ioc 0 1)) (gd : DifferentiableOn ℝ g (Ioo 0 1))
    (hc : ContinuousOn h (Ioc 0 1)) (hd : DifferentiableOn ℝ h (Ioo 0 1))
    (bounded : n ≠ 1 → ∃ M : ℝ, ∀ r ∈ Ioc 0 a₀, (h r - (n-2 : ℝ) * g r)^2 ≤ M)
    (flat : ∀ x ∈ Ioo 0 a₀, α x = 2)
    (bounds : ∀ x ∈ Ioo 0 1, α x ∈ Icc (0 : ℝ) 2)
    (dg : ∀ x ∈ Ioo 0 1, x * deriv g x =
      (2 - α x) * g x + ((α x + (n : ℝ)^2 - 4) / ((n : ℝ)^2 - 2)) * h x)
    (dh : ∀ x ∈ Ioo 0 1, x * deriv h x =
      ((n : ℝ)^2 - 2 - α x) * g x - (α x + 2) * h x)
    (matchBC : ((n : ℝ)^2 - 2) * g 1 + (n - 2 : ℝ) * h 1 = 0)
    (radial : ∀ x ∈ Ioc 0 1, f x = x * g x)
    (angular : ∀ x ∈ Ioc 0 1, n * d x = x * (-2 * g x - h x)) :
    ∀ x ∈ Ioc 0 1, f x = (if n = 1 then f 1 else 0) ∧ d x = -f x := by
  intro x hx
  by_cases h1 : n = 1
  · subst n
    norm_num at dg dh matchBC angular ⊢
    have eqg : ∀ r ∈ Ioo 0 1, r * deriv g r =
        (2 - α r) * g r + (3 - α r) * h r := by
      intro r hr
      rw [dg r hr.1 hr.2]
      ring
    obtain ⟨gx, hneg⟩ := first_mode_translation gc gd hc hd (fun r hr => (bounds r hr).2)
      eqg (fun r hr => dh r hr.1 hr.2) (by linarith) x hx
    rw [radial x hx, radial 1 ⟨one_pos, le_rfl⟩, angular x hx.1 hx.2, hneg, one_mul]
    exact ⟨gx, by ring⟩
  · rw [ite_eq_right h1]
    have hn2 : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    obtain ⟨gx, hx'⟩ := higher_mode_zero ha₀ ha₁ hn2 gc gd hc hd (bounded h1) flat bounds dg dh
      matchBC x hx
    have dn := angular x hx
    simp only [gx, hx', mul_zero, sub_zero] at dn
    have nz : (n : ℝ) ≠ 0 := by linarith
    simp [radial x hx, gx, (mul_eq_zero.mp dn).resolve_left nz]

end Dust.Modes
#print axioms Dust.Modes.higher_mode_zero
#print axioms Dust.Modes.first_mode_translation
#print axioms Dust.Modes.only_translation
