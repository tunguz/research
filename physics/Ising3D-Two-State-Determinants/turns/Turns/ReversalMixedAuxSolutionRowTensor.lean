import Turns.ReversalMixedAxisActual
import Turns.ReversalProjectionRows

/-!
# Raw one-axis determinant

The outer variable is the thermal variable Y. The next variable records
total perturbation degree. The two variables in the Laurent coefficients
record the independent powers of η and ℓ.
-/

noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries

variable {R : Type*} [CommRing R]

def phi : R →+* (LaurentPolynomial R)⟦X⟧⟦X⟧ :=
  (C.comp C).comp LaurentPolynomial.C

def rawTensor (B P Q : R) : (LaurentPolynomial R⟦X⟧⟦X⟧)⟦X⟧⟦X⟧ :=
  tensor X (C X * phi X) (phi (C (C B))) (C X * phi (C X))
    (phi (C (C P))) (phi (C (C Q))) (C (C (LaurentPolynomial.T 1)))
    (C (C (LaurentPolynomial.T (-1))))

end Turns.ReversalMixed.Axis
