import Ring.Parametrix

noncomputable section
open MeasureTheory TemperedDistribution
namespace Dust.Spectral

abbrev Coeff := Lp ℂ 2 (volume : Measure Plane)
abbrev Pair := Coeff × Coeff
abbrev Fields := Field × Field

/-- The Hˢ coordinate x represents the distribution B⁻ˢ x. -/
def represent (s : ℝ) : Coeff →L[ℝ] Field :=
  ((besselPotential Plane ℂ (-s)).comp (Lp.toTemperedDistributionCLM ℂ volume 2)).restrictScalars ℝ

set_option maxHeartbeats 800000 in
theorem represented (s : ℝ) (x : Coeff) (f : Field) :
    represent s x = f ↔ besselPotential Plane ℂ s f = (x : Field) :=
  besselPotential_neg_apply_eq_iff s (x : Field) f

theorem represent_injective (s : ℝ) : Function.Injective (represent s) := by
  intro x y h
  have hx := (represented s x _).mp h
  have hy := (represented s y _).mp rfl
  exact (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := (volume : Measure Plane)) (p := 2))) (hx.symm.trans hy)

def realize (s : ℝ) : Pair →L[ℝ] Fields := (represent s).prodMap (represent s)

def Regular (s : ℝ) (f : Fields) := MemSobolev s 2 f.1 ∧ MemSobolev s 2 f.2

theorem realize_injective (s : ℝ) : Function.Injective (realize s) :=
  fun _ _ h => Prod.ext (represent_injective s (congrArg Prod.fst h))
    (represent_injective s (congrArg Prod.snd h))

theorem realize_iff (s : ℝ) (f : Fields) : (∃ x, realize s x = f) ↔ Regular s f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.1,(represented s x.1 _).mp rfl⟩,⟨x.2,(represented s x.2 _).mp rfl⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨(x,y),Prod.ext ((represented s x _).mpr hx) ((represented s y _).mpr hy)⟩

theorem realize_regular (s : ℝ) (x : Pair) : Regular s (realize s x) :=
  (realize_iff s _).mp ⟨x,rfl⟩

theorem Regular.mono {s t : ℝ} {f : Fields} (h : Regular s f) (ht : t ≤ s) :
    Regular t f := ⟨h.1.mono ht,h.2.mono ht⟩
end Dust.Spectral
