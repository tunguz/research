import Turns.ReversalMixedRawRegular
import Turns.ReversalMixedLift

/-!
# Sampling the three implicit coefficients

The input indices are ordered by powers of E, ρ and ℓ, respectively.
The three arguments of an entry are Q−1, P−2 and B−1. The series are
already divided by E for the first two entries and E² for the moving
entry. The latter includes the factor four.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial Reversal.Poles

variable {R k : Type*} [CommRing R] [Field k]

abbrev Triple (R : Type*) := R × R × R

structure Readings (R : Type*) where
  first : Triple ℕ → R → R → R → R
  second : Triple ℕ → R → R → R → R
  moving : Triple ℕ → R → R → R → R

def Approx (I : Ideal R) (s : Set (R × R × R)) (f : R → R → R → R) (p : Tri R) :=
  ∀ x y z, (x,y,z) ∈ s → subst x y z p - f x y z ∈ I

def Approximable (φ : R →+* k) (I : Ideal R) (f : R → R → R → R) :=
  ∀ s : Set (R × R × R), s.Finite →
    (∀ x y z, (x,y,z) ∈ s → φ x=0 ∧ φ y=0 ∧ φ z=0) → ∃ p, Approx I s f p

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def weight (E r l : R) (i : Triple ℕ) := E^i.1 * (r^i.2.1*l^i.2.2)

def Sums (E r l : integers K) (f : Triple ℕ → integers K → integers K → integers K → integers K)
    (x y z : integers K) :=
  HasSum (fun i => (integers K).subtype (weight E r l i * f i x y z)) 0

structure Solution (m : Readings (integers K)) (E r l x y z : integers K) : Prop where
  first : Sums E r l m.first x y z
  second : Sums E r l m.second x y z
  moving : Sums E r l m.moving x y z

structure AxisSolution (m : Readings (integers K)) (E l x y z : integers K) : Prop where
  first : Sums E 0 l m.first x y z
  second : Sums E 0 l m.second x y z

end Turns.ReversalMixed.Implicit
