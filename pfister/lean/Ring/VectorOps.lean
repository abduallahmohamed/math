import Ring.Parametrix

noncomputable section
open LineDeriv
namespace Dust.Spectral

private def derivAt (i : Fin 2) : Field →L[ℝ] Field :=
  lineDerivOpCLM ℝ Field (axes i)

def Lmap : (Field × Field) →L[ℝ] (Field × Field) :=
  let f := ContinuousLinearMap.fst ℝ Field Field
  let g := ContinuousLinearMap.snd ℝ Field Field
  ((derivAt 0).comp f + (derivAt 1).comp g).prod
    ((derivAt 0).comp g - (derivAt 1).comp f)

theorem Lmap_apply (x : Field × Field) :
    Lmap x = (divergence x.1 x.2, curl x.1 x.2) := rfl

def Qmap (n : ℕ) : (Field × Field) →L[ℝ] (Field × Field) :=
  let d := ContinuousLinearMap.fst ℝ Field Field
  let c := ContinuousLinearMap.snd ℝ Field Field
  let r := (reconstruct n).restrictScalars ℝ
  (r.comp ((derivAt 0).comp d - (derivAt 1).comp c)).prod
    (r.comp ((derivAt 1).comp d + (derivAt 0).comp c))

theorem Qmap_apply (n : ℕ) (x : Field × Field) :
    Qmap n x = Q n x.1 x.2 := rfl

def Smap (n : ℕ) : (Field × Field) →L[ℝ] (Field × Field) :=
  let b := (smoothPart n).restrictScalars ℝ
  b.prodMap b

theorem Smap_apply (n : ℕ) (x : Field × Field) :
    Smap n x = (smoothPart n x.1, smoothPart n x.2) := rfl

theorem Smap_add_Qmap_Lmap (n : ℕ) (x : Field × Field) :
    Smap n x + Qmap n (Lmap x) = x :=
  Q_identity n x.1 x.2

end Dust.Spectral
#print axioms Dust.Spectral.Smap_add_Qmap_Lmap
