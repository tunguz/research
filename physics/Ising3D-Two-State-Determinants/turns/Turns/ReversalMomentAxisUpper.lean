import Turns.ReversalMomentAxis
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Upper single-axis term

Take the constant Laurent coefficient after reducing the inactive axes.
The variable in the coefficients is τ. The Laurent factors use the same
arbitrary t-series with t(0)=1, so in particular the calculation applies
to the expansion with t²=1−τ. Frobenius acts on both inactive directions.
-/

noncomputable section
namespace Turns.ReversalMoment
open AddMonoidAlgebra PowerSeries

abbrev Inactive (R : Type*) [CommRing R] := AddMonoidAlgebra R⟦X⟧ (ℤ × ℤ)

variable {R : Type*} [CommRing R]

def rootA (p e : R) (t : R⟦X⟧) : Inactive R :=
  single 0 (C (-(2*p+8*e)) + 2*C e*(1+t^2)) -
  (single (1,0) (C e*t) + single (-1,0) (C e*t) +
    single (0,1) (C e*t) + single (0,-1) (C e*t))

theorem rootA_at_zero (p e : R) {t : R⟦X⟧} (ht : constantCoeff t = 1) :
    constantCoeff ((rootA p e t).coeff 0) = -(2*p + 4*e) := by
  simp only [rootA, coeff_sub, coeff_add, Finsupp.sub_apply, Finsupp.add_apply,
    coeff_single, Finsupp.single_apply]
  norm_num [Prod.ext_iff, ht, map_ofNat]
  ring

variable [CharP R 3]

theorem constant_cube (A : Inactive R) :
    (A ^ 3).coeff 0 = (A.coeff 0)^3 := by
  let : CharP R⟦X⟧ 3 := charP_of_injective_ringHom C_injective 3
  let : CharP (Inactive R) 3 :=
    ⟨fun n => by rw [AddMonoidAlgebra.natCast_def, single_eq_zero, CharP.cast_eq_zero_iff R⟦X⟧ 3]⟩
  induction A using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [add_pow_char, coeff_add, Finsupp.add_apply, hf, hg]
  | single d r =>
    simp only [single_pow, coeff_single, Finsupp.single_apply,
      nsmul_eq_zero_iff_right (by decide : 3 ≠ 0)]
    split <;> simp

theorem constant_n (A : Inactive R) (t : ℕ) :
    (A ^ (3^t)).coeff 0 = (A.coeff 0) ^ (3^t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, constant_cube, ih, pow_mul]

/-- The linear term in τ vanishes for every exponent divisible by three. -/
theorem inactive_first (A : Inactive R) {j : ℕ} (hj : 3 ∣ j) :
    PowerSeries.coeff 1 ((A^j).coeff 0) = 0 := by
  obtain ⟨m,rfl⟩ := hj
  rw [mul_comm, pow_mul, constant_cube, PowerSeries.coeff_one_pow,
    CharP.cast_eq_zero R 3, zero_mul, zero_mul]

/-- In characteristic three, minus one half equals one. -/
def secondFactor (R : Type*) [CommRing R] (n : ℕ) : R :=
  (n : R) * (cat n : R)

theorem secondFactor_double (n : ℕ) :
    2 * secondFactor R n = - ((n : R) * (cat n : R)) := by
  have h : (3:R) = 0 := by simpa using CharP.cast_eq_zero R 3
  unfold secondFactor
  linear_combination (n : R) * (cat n : R) * h

/-- The coefficient from η₃ is arbitrary. The three factors appearing
in the upper single-axis contribution vanish in the sum. -/
theorem upper_single {t l : ℕ} (ht : 0 < t) (hl : l = 1 ∨ l = 2 ∨ l = 5)
    (A : Inactive R) (hA : constantCoeff (A.coeff 0) = 0) (E : R) :
    let M := l * 3^t
    (Nat.centralBinom (M-1) : R) * E +
      secondFactor R (M-1) * constantCoeff ((A^M).coeff 0) +
      (cat (M-1) : R) * PowerSeries.coeff 1 ((A^M).coeff 0) = 0 := by
  dsimp only
  have hp : 0 < l := by omega
  rw [upper_central ht hp, inactive_first A (dvd_mul_of_dvd_right (dvd_pow_self _ ht.ne') _),
    zero_mul, zero_add, mul_zero, add_zero, secondFactor, upper_cat ht hl]
  split
  · subst l
    rw [one_mul, constant_n, map_pow, hA, zero_pow (by positivity : 3^t ≠ 0), mul_zero]
  · rw [mul_zero, zero_mul]

/-- With k=2M−2 only j=M can support the first sum since degτ(η₃) ≤ 2. -/
theorem upper_select {j M u : ℕ} (hM : 0 < M)
    (hu : u ≤ 2) (he : 2*j = 1+(2*M-2)+u) : j = M ∧ u = 1 := by
  omega

theorem upper_root {t l : ℕ} (ht : 0 < t) (hl : l = 1 ∨ l = 2 ∨ l = 5)
    (p e : R) (hp : 2*p+4*e = 0) (v : R⟦X⟧) (hv : constantCoeff v = 1) (E : R) :
    let M := l * 3^t
    let A := rootA p e v
    (Nat.centralBinom (M-1) : R) * E +
      secondFactor R (M-1) * constantCoeff ((A^M).coeff 0) +
      (cat (M-1) : R) * PowerSeries.coeff 1 ((A^M).coeff 0) = 0 :=
  upper_single ht hl (rootA p e v) (by rw [rootA_at_zero _ _ hv, hp, neg_zero]) E

end Turns.ReversalMoment
