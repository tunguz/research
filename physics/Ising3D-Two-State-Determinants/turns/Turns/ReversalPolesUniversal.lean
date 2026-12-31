import Turns.ReversalProjectionMomentsCapTensor

/-!
# The ungraded two-parameter Laurent symbol

Here the reciprocal variable a₀ and the scale marker t are independent
polynomial variables. The grading sends a₀ to a₀ t and t to t. In the
target the middle series variable is reserved for the phase moments.
-/

noncomputable section
namespace Turns.ReversalMixed.Universal
open PowerSeries Reversal.ProjectionMoments Reversal.ProjectionMoments.Pole.Explicit

abbrev Base (K : Type*) [CommRing K] := Polynomial (Polynomial K)

def a (K : Type*) [CommRing K] : Base K := Polynomial.C Polynomial.X

def t (K : Type*) [CommRing K] : Base K := Polynomial.X

def k (K : Type*) [CommRing K] : K →+* Base K := Polynomial.C.comp Polynomial.C

variable {K : Type*} [CommRing K]

def data (M B ρ ℓ p E q : K) : Input (Base K) :=
  ⟨a K, k K M, k K B, k K ρ * t K, k K ℓ * t K, k K p, k K q, k K E⟩

def tensor (M B ρ ℓ p E q : K) : PowerSeries (Phases (Base K)) :=
  Input.Formula.value (data M B ρ ℓ p E q) C X (C (const (t K)))

theorem tensor_constant (M B ρ ℓ p E q : K) :
    constantCoeff (tensor M B ρ ℓ p E q) = 1 := by
  simp [tensor, Input.Formula.value, Input.Formula.delta, Input.Formula.pairTerm,
    Input.Formula.H, Input.Formula.F, Input.Formula.L]

def H [Algebra ℚ K] (M B ρ ℓ p E q : K) : PowerSeries (Phases (Base K)) :=
  logOf (tensor M B ρ ℓ p E q)

def grade (K : Type*) [CommRing K] : Base K →+* PowerSeries (A K) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (C.comp (C.comp C)) (C (C X) * X)) X

@[simp] theorem grade_k (x : K) : grade K (k K x) = val x := by
  simp [grade, k, Polynomial.eval₂RingHom, val]

@[simp] theorem grade_t : grade K (t K) = X := by
  simp [grade, t, Polynomial.eval₂RingHom]

@[simp] theorem grade_a : grade K (a K) = C (C X) * X := by
  simp [grade, a, Polynomial.eval₂RingHom]

end Turns.ReversalMixed.Universal
