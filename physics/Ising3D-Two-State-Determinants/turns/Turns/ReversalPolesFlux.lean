import Mathlib.RingTheory.LaurentSeries

/-!
# Weighted Laurent coefficients for the straight pole

The outer variable has weight four and the inner Laurent variable
has weight one. Negative inner exponents are allowed at every outer order.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux

abbrev Graded (A : Type*) [CommRing A] := PowerSeries (LaurentSeries A)
variable {A : Type*} [CommRing A]

def At (n : ℤ) (f : Graded A) : Prop :=
  ∀ j : ℕ, ∀ i : ℤ, i + 4*j < n → (PowerSeries.coeff j f).coeff i = 0

def Close (n : ℤ) (f g : Graded A) : Prop := At n (f-g)

def tick (i : ℤ) (a : A) : Graded A := PowerSeries.C (HahnSeries.single i a)

def logN [Algebra ℚ A] (N : ℕ) (f : Graded A) :=
  ∑ j ∈ Finset.range N, algebraMap ℚ (Graded A) (-1/((j:ℚ)+1)) * (1-f)^(j+1)

end Turns.Reversal.Straight.Flux
