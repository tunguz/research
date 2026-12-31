import Turns.ReversalProjectionMomentsIdeal
import Turns.ReversalDecayProjection
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Passing the uniform phase window through formal series

The outer coordinate below is Y. The coefficient support in the Laurent
phases is allowed to grow arbitrarily with Y-degree.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Finset RepeatDegree

variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries (Phases R⟦X⟧)

def Bound (n : ℕ) (P : PS R) := ∀ j, Bounded (coeff j P) n
def Local (m : ℕ) (P : PS R) := ∀ j, Centered m (coeff j P)
def test (R : Type*) [CommRing R] (m r : ℕ) : Phases R⟦X⟧ →+ R :=
  (coeff r).toAddMonoidHom.comp (T (channel R m 0) (channel R m 1) (channel R m 2))

def output (m r : ℕ) (P : PS R) : R⟦X⟧ := mk fun j => test R m r (coeff j P)

variable {m r n : ℕ} {P Q : PS R}

theorem Bound.mul (hP : Bound n P) (hQ : Bound 0 Q) : Bound n (P*Q) := by
  intro j
  rw [coeff_mul]
  exact bounded_sum fun _ _ => (hP _).mul (hQ _)

theorem Bound.const_mul (hP : Bound n P) {A : Phases R⟦X⟧} (h : Bounded A 0) :
    Bound n (P*C A) := by
  intro j
  rw [coeff_mul_C]
  exact (hP _).mul h

private theorem test_centered (k a b c j : ℕ) (h : 3 * max (2*r) n < k+a+b+c)
    (hP : Bound n P) (hQ : Local m Q) :
    test R m r (coeff j (P * Q^k) * localVar _ m 0^a * localVar _ m 1^b *
      localVar _ m 2^c) = 0 := by
  induction k generalizing a b c j P with
  | zero =>
    have hh := shift_window m r n 0 a b c h _ _ (hP j) Centered.zero
    rw [pow_zero, mul_one]
    rw [pow_zero, mul_one] at hh
    exact X_pow_dvd_iff.mp hh r (by omega)
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, coeff_mul, sum_mul, sum_mul, sum_mul, map_sum]
    refine sum_eq_zero fun z _ => ?_
    obtain ⟨A,B,D,ha,hb,hd,he⟩ := hQ z.2
    have hh (X : Phases R⟦X⟧) (hx : Bounded X 0) (u v w : ℕ)
        (hi : 3 * max (2*r) n < k+u+v+w) :
        test R m r (coeff z.1 (P*Q^k) * X * localVar _ m 0^u * localVar _ m 1^v *
          localVar _ m 2^w) = 0 := by
      have hy := ih u v w z.1 hi (hP.const_mul hx)
      rw [mul_right_comm P, coeff_mul_C] at hy
      exact hy
    have eq (Z : Phases R⟦X⟧) :
        Z * coeff z.2 Q * localVar _ m 0^a * localVar _ m 1^b * localVar _ m 2^c =
        Z * A * localVar _ m 0^(a+1) * localVar _ m 1^b * localVar _ m 2^c +
        Z * B * localVar _ m 0^a * localVar _ m 1^(b+1) * localVar _ m 2^c +
        Z * D * localVar _ m 0^a * localVar _ m 1^b * localVar _ m 2^(c+1) := by
      rw [he]
      ring
    rw [eq, map_add, map_add, hh A ha _ _ _ (by omega), hh B hb _ _ _ (by omega),
      hh D hd _ _ _ (by omega), add_zero, add_zero]

theorem output_nil (k : ℕ) (hk : 3 * max (2*r) n < k)
    (hP : Bound n P) (hQ : Local m Q) : output m r (P * Q^k) = 0 := by
  ext1 j
  rw [output, coeff_mk, map_zero]
  simpa only [pow_zero, mul_one] using test_centered k 0 0 0 j hk hP hQ

theorem output_add (P Q : PS R) : output m r (P + Q) = output m r P + output m r Q := by
  ext1 j
  simp [output]

theorem output_upper (hP : Upper n P) : Upper n (output m r P) := by
  intro j hj
  rw [output, coeff_mk, hP j hj, map_zero]

def scalar (R : Type*) [CommRing R] : R →+* Phases R⟦X⟧ :=
  AddMonoidAlgebra.singleZeroRingHom.comp C

theorem test_mul_scalar (x : R) (A : Phases R⟦X⟧) :
    test R m r (A * scalar R x) = test R m r A * x := by
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, map_add, add_mul]
  | single e t =>
    change coeff _ (T _ _ _ (_ * AddMonoidAlgebra.single 0 (C x))) =
      coeff _ (T _ _ _ _) * x
    rw [AddMonoidAlgebra.single_mul_single, add_zero, T_single, T_single,
      mul_right_comm t (C x), mul_right_comm _ (C x), mul_right_comm _ (C x), coeff_mul_C]

theorem output_scalar (A : R⟦X⟧) :
    output m r (P * PowerSeries.map (scalar R) A) = output m r P * A := by
  ext1 j
  simp only [output, coeff_mk, coeff_mul, coeff_map, map_sum, test_mul_scalar]

end Turns.Reversal.ProjectionMoments.Pole
