import Ising.Shared.Criticality.InfraredBounds.Definitions

/-!
# Shifted partition sum in a uniform magnetic field

The bond shift is the antisymmetric part of `f`. Taking
`f x y = a x - a y` gives the vertex shifts of Appendix A.
-/

namespace Magnetization

open Ising3D

noncomputable def fieldZ {V : Type*} [DecidableEq V] (Vs : Finset V)
    (E : Finset (Sym2 V)) (K h : ℝ) (f : V → V → ℝ) : ℝ :=
  ∑ S ∈ Vs.powerset, Real.exp (h * (∑ x ∈ Vs, spin S x) - K / 2 * ∑ e ∈ E, infraTerm f S e)

end Magnetization
