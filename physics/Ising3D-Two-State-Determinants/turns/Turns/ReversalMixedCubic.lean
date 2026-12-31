import Turns.ReversalMixedCommon
import Turns.ReversalDecayEuler

/-!
# The common-pole calculation on projected power series

The formal coefficient extraction below permits arbitrary integral terms
starting in degree four and an arbitrary integral Euler derivative in
degree three. Only the reduction of the remaining cubic term is prescribed.
-/
noncomputable section
namespace Turns.ReversalMixed
open PowerSeries

variable {R k : Type*} [CommRing R] [Field k]

def geo (d : R) : PowerSeries R := mk fun n => d^n

theorem geo_identity (d : R) : (1-C d*X)*geo d = 1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero => simp [geo]
  | succ n =>
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul]
    simp [geo,pow_succ',coeff_one]

def moving (a b d : R) : PowerSeries R := C a*geo d+C b*(geo d)^2

theorem moving_coeff (a b d : R) (n : ℕ) :
    coeff n (moving a b d) = d^n*(a+((n:R)+1)*b) := by
  rw [moving,map_add,coeff_C_mul,coeff_C_mul,pow_two,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [geo,coeff_mk]
  have he : (∑ i ∈ Finset.range (n+1), d^i*d^(n-i)) = ((n:R)+1)*d^n := by
    calc
      _ = ∑ _i ∈ Finset.range (n+1), d^n := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      _ = _ := by simp [nsmul_eq_mul]
  rw [he]
  ring

def euler (f : PowerSeries R) := X * derivative f

lemma euler_coeff (f : PowerSeries R) (n : ℕ) : coeff n (euler f) = (n:R)*coeff n f := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

/-- The specialization of J₃ after setting q/p = -1 and ρ = ℓ = 0. -/
def third (c : R) : PowerSeries R := C (-2)*((geo c)^3 * X^3)

theorem third_coeff [IsDomain R] [CharZero R] {c : R} {J : PowerSeries R}
    (h : C 3 * J = C (-4) * euler (third c)) : coeff 3 J = 8 := by
  have eq := congrArg (coeff 3) h
  rw [coeff_C_mul,coeff_C_mul,euler_coeff,third,coeff_C_mul,
    coeff_mul_X_pow _ 3 0,coeff_zero_eq_constantCoeff,map_pow] at eq
  simp [geo] at eq
  apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
  linear_combination eq

/-- Common projected equation with the quadratic shape and the
specialized integral cubic expression. The constants a,b absorb -2. -/
def CommonExpansion (φ : R →+* k) (p : R) : Prop :=
  ∃ (a b d c : R) (G H J T : PowerSeries R),
    C (p^2)*euler (moving a b d) + C (p^3)*(euler G+H) + C (p^4)*T = 0 ∧
    C 3*J = C (-4)*euler (third c) ∧ PowerSeries.map φ H = PowerSeries.map φ J

theorem no_common_expansion [IsDomain R] [CharZero R] [CharP k 3]
    (φ : R →+* k) {p : R} (hz : φ p = 0) (hp : p ≠ 0) :
    ¬ CommonExpansion φ p := by
  rintro ⟨a,b,d,c,G,H,J,T,h,hJ,hH⟩
  let g := fun n => coeff n G
  let u := fun n => coeff n H + p * coeff n T
  have hu : φ (u 3) = 8 := by
    have hx := congrArg (coeff 3) hH
    rw [coeff_map,coeff_map,third_coeff hJ,map_ofNat] at hx
    simp [u,hz,hx]
  apply no_common (a := a) (b := b) (d := d) (G := g) φ hp hu
  intro n
  have he := congrArg (coeff n) h
  simp only [map_add,coeff_C_mul,euler_coeff,moving_coeff,map_zero] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  unfold g u
  linear_combination he


/-- In fact only the third residue of the integral tail is needed. -/
def CommonSeries (φ : R →+* k) (p : R) : Prop :=
  ∃ (a b d : R) (U : PowerSeries R),
    euler (moving a b d) + C p*U = 0 ∧ φ (coeff 3 U) = 8

theorem no_common_series [IsDomain R] [CharP k 3]
    (φ : R →+* k) {p : R} (hp : p ≠ 0) : ¬ CommonSeries φ p := by
  rintro ⟨a,b,d,U,h,hu⟩
  apply no_common (a := a) (b := b) (d := d) (G := fun _ => 0)
    (H := fun n => coeff n U) φ hp hu
  intro n
  have he := congrArg (coeff n) h
  rw [map_add,coeff_C_mul,euler_coeff,moving_coeff,map_zero] at he
  linear_combination he

end Turns.ReversalMixed
