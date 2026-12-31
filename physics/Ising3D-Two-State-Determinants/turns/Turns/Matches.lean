import Turns.Walk

namespace Turns.Walk

/-- Agreement in every positive degree of the target series with the scaled
constant term of the formal trace logarithm. Indexing by `n + 1` avoids division
and imposes no condition on the constant coefficient of `f`. -/
def Matches {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : ℕ → ℚ) (l : R) (T : Blocks R) : Prop :=
  ∀ n : ℕ, -l * moment T (n + 1) = algebraMap ℚ R (((n : ℚ) + 1) * f (n + 1))

end Turns.Walk
