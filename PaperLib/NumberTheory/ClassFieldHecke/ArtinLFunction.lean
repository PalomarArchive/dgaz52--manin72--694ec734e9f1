module

public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.LFunctions.Hecke.EulerCorrection
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation

/- Adapted from PaperLib under Apache 2.0. Only the identity character is needed. -/
public noncomputable section

namespace TauCeti
open TauCeti.GlobalNumberFields

namespace GlobalNumberFields.RayClassCharacter
variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- The unitary ideal weight of the trivial ray class character modulo `Modulus.one K` is `1`. -/
@[simp]
theorem toUnitaryIdealWeight_one_modulus_one :
    (1 : RayClassCharacter (Modulus.one K)).toUnitaryIdealWeight = 1 :=
  Subtype.ext <| by
    simp [← MultiplicativeIdealWeight.one_restrictAway]

end GlobalNumberFields.RayClassCharacter
end TauCeti
