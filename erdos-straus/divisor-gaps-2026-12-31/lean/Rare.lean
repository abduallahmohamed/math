import RareCore
import Denom
import Stepanov
import PolyRows

/-! For the two smallest remaining indices, square classes forced by the
least nonresidue restrict each parameter to a half-density sieve. -/
namespace Rare

theorem sieve : SieveBound := Denom.bound

theorem steps : SquareCount := Stepanov.bound

theorem bound : Conclusion :=
  combine (T := PolyRows.threshold) steps sieve PolyRows.forward PolyRows.backward

theorem bound14 : ForwardConclusion :=
  forwardBound (T := PolyRows.threshold) steps sieve PolyRows.forward

#print axioms bound
#print axioms bound14
end Rare
