import Turns.ReversalStraightLimitDet
import Turns.PrecisionDerivative

/-!
# The derivative of the limiting determinant

All identities in this file are integral, with no division by three.
The derivative uses bond degree; the variable x of the paper is X².
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

def origin (n : ℕ) : Series A →+ A where
  toFun P := (coeff n P).coeff 0
  map_zero' := by simp
  map_add' := by simp

theorem origin_def (n : ℕ) (P : Series A) : origin n P = (coeff n P).coeff 0 := rfl

theorem origin_nat (n k : ℕ) (P : Series A) : origin n ((k : Series A) * P) = (k : A) * origin n P := by
  rw [origin_def, origin_def, coeff_natCast_mul, AddMonoidAlgebra.coeff_natCast_mul]

theorem origin_num (n k : ℕ) [k.AtLeastTwo] (P : Series A) :
    origin n (OfNat.ofNat k * P) = OfNat.ofNat k * origin n P := by
  simpa only [Nat.cast_ofNat] using origin_nat n (OfNat.ofNat k) P

theorem origin_gt {m n : ℕ} (h : n < m) (P : Series A) :
    origin n (X^m * P) = 0 := by
  rw [origin_def, coeff_X_pow_mul', ite_eq_right h.not_ge]
  simp

theorem coeff_V (n : ℕ) (P : Series A) : coeff n (V P) = origin n (X * logarithmic P) := by
  cases n <;> simp [origin_def,V,ghost]

def log3 (Z : Series A) := 6 * Z + 3 * Z^2 + 2 * Z^3

/-- The first three powers suffice. The error in six times the Euler
derivative contains the factor X Z³, of degree at least thirteen. -/
theorem V_log3 (Z : Series A) (hZ : X^4 ∣ Z) {n : ℕ} (hn : n ≤ 12) :
    6 * coeff n (V (1-Z)) = -(n : A) * origin n (log3 Z) := by
  obtain ⟨W,hW⟩ := hZ
  have hc : constantCoeff (1-Z) = 1 := by simp [hW]
  have hd : derivative (log3 Z) = (6 + 6 * Z + 6 * Z^2) * derivative Z := by
    rw [log3,map_add,map_add,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
      derivative_pow,derivative_pow]
    have hdnum (k : ℕ) : derivative (k : Series A) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := Laurent A)),derivative_C]
    rw [show derivative (2 : Series A) = 0 by simpa using hdnum 2,
      show derivative (3 : Series A) = 0 by simpa using hdnum 3,
      show derivative (6 : Series A) = 0 by simpa using hdnum 6]
    norm_num [smul_eq_mul]
    ring
  have hz : logarithmic (1-Z) * (1-Z) = -derivative Z := by
    rw [← dlog hc,map_sub,derivative_one,zero_sub]
  have he : 6 * (X * logarithmic (1-Z)) + X * derivative (log3 Z) =
      X^13 * (6 * W^3 * logarithmic (1-Z)) := by
    rw [hd, ← neg_eq_iff_eq_neg.mpr hz, hW]
    ring
  have ht := congrArg (origin n) he
  rw [map_add,origin_num,origin_gt (by omega), origin_def _ (X * derivative _),
    Ising3D.coeff_X_mul_derivative,AddMonoidAlgebra.coeff_natCast_mul,← origin_def] at ht
  rw [coeff_V,neg_mul]
  exact eq_neg_of_add_eq_zero_left ht

/-- The scalar Euler derivative of a series with constant term one. -/
def euler (P : A⟦X⟧) : A⟦X⟧ := X * (derivative P * invOfUnit P 1)

theorem euler_mul {P Q : A⟦X⟧} (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) :
    euler (P*Q) = euler P + euler Q := by
  rw [euler,euler,euler,Precision.derivative_mul _ _ hP hQ,mul_add]

theorem euler_pow {P : A⟦X⟧} (hP : constantCoeff P = 1) (n : ℕ) :
    euler (P^n) = n * euler P := by
  induction n with
  | zero => simp [euler]
  | succ n ih =>
    rw [pow_succ,euler_mul (by simp [hP]) hP,ih,Nat.cast_succ,add_mul,one_mul]

theorem euler_eq {P W : A⟦X⟧} (hP : constantCoeff P = 1)
    (h : W * P = X * derivative P) : euler P = W := by
  rw [euler, ← mul_assoc, ← h, mul_assoc,mul_invOfUnit _ _ hP,mul_one]

theorem euler_norm {P : Series A} (hP : constantCoeff P = 1) :
    euler (normSeries P) = V P :=
  euler_eq (normSeries_constant _) (solves hP).eq

@[simp] theorem shift_zero (c : A) : constantCoeff (shift c) = 0 := by
  simp [shift,constantPhase]

@[simp] theorem P2_one (r D c : A) : constantCoeff (P2 r D c) = 1 := by simp [P2]
@[simp] theorem P3_one (r D c : A) : constantCoeff (P3 r D c) = 1 := by simp [P3]

theorem LimitNorm.derivative {r D c : A} {N W : A⟦X⟧} (h : LimitNorm r D c N)
    (hN : constantCoeff N = 1) (hW : W * N = X * derivative N) :
    W + 6 * V (P2 r D c) + 24 * V (L r 0 0) =
      V (P3 r D c) + 6 * V (P2 r 0 (c+D)) + 12 * (V (L r (-D) 0) + V (L r D 0)) := by
  unfold LimitNorm at h
  have he := congrArg euler h
  simp only [euler_mul hN (by simp [normSeries_constant] : constantCoeff (normSeries (P2 r D c)^6) = 1),
    euler_mul (by simp [normSeries_constant,hN] :
      constantCoeff (N * normSeries (P2 r D c)^6) = 1)
      (by simp : constantCoeff ((normSeries (L r 0 0)^2)^12) = 1)] at he
  rw [euler_mul (by simp [normSeries_constant]) (by simp [normSeries_constant]),
    euler_mul (normSeries_constant _) (by simp [normSeries_constant]),
    euler_pow (by simp [normSeries_constant]),euler_pow (by simp),
    euler_pow (by simp),euler_pow (by simp [normSeries_constant]),
    euler_pow (by simp [normSeries_constant]),
    euler_mul (normSeries_constant _) (normSeries_constant _), euler_eq hN hW] at he
  simp only [euler_norm (L_one _ _ _),euler_norm (P2_one _ _ _),euler_norm (P3_one _ _ _),
    Nat.cast_ofNat] at he
  linear_combination he

end Turns.Reversal.Straight.Boundary
