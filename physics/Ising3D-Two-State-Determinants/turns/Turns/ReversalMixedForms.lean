import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# The five leading forms on the mixed branches
-/
namespace Turns.ReversalMixed

/-- Sign conventions and half-length indices in equation mixed-forms. -/
def A {R : Type*} [CommRing R] (n : ℕ) (K ρ ℓ : R) : R :=
  match n with
  | 2 => -K^2 + ρ*ℓ + ℓ^2
  | 3 => ℓ^3
  | 4 => -K^4 - ρ^4 - ρ^3*ℓ
  | 5 => -K^4*(ρ+ℓ) + K^2*(ρ^3+ℓ^3) + (ρ+ℓ)*(ρ^4-ℓ^4)
  | 7 => K^6*(ρ+ℓ) - K^4*(ρ^3+ℓ^3)
  | _ => 0

lemma A_scale {R : Type*} [CommRing R] (n : ℕ) (s K ρ ℓ : R) :
    A n (s*K) (s*ρ) (s*ℓ) = s^n * A n K ρ ℓ := by
  unfold A
  split <;> ring

lemma map_A {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (K ρ ℓ : R) :
    f (A n K ρ ℓ) = A n (f K) (f ρ) (f ℓ) := by
  unfold A
  split <;> simp

end Turns.ReversalMixed
