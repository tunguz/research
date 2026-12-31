import Turns.ReversalStraightLimit

/-!
# Divided-derivative computation for the straight boundary

Work over an arbitrary commutative ring for the polynomial identities.
Division by six is only cancelled over a characteristic-zero domain,
before reducing in the residue field. The input to this file is the
finite phase-average formula, which is given explicitly below.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries

section Computation
variable {A : Type*} [CommRing A]

/-- Phase average of the k-th inverse power at degree n. Taking the
constant term pairs 2i horizontal steps. The remaining geometric expansion
supplies the last binomial coefficient. -/
def axis (R D : A) (k n : ℕ) : A :=
  ∑ i ∈ Finset.range (n+1),
    ((k+2*i-1).choose (2*i) * (2*i).choose i * (k+i+n-1).choose (n-i) : ℕ) *
    (R^i * (-(R+D))^(n-i))

/-- Twice the single-axis Euler derivative at a positive degree. -/
def single (R D : A) (n : ℕ) : A :=
  (R+D) * axis R D 1 (n-1) - axis R D 1 n

/-- The pair correction with two equal inverse powers. -/
def pair (R D C : A) (k n : ℕ) : A :=
  if 2*k ≤ n then
    C^(2*k) * ∑ i ∈ Finset.range (n-2*k+1),
      axis R D k i * axis R D k (n-2*k-i)
  else 0

/-- Three inverse powers. The prefactor has degree k₁+k₂+k₃. -/
def triple (R D C : A) (k₁ k₂ k₃ n : ℕ) : A :=
  let j := k₁ + k₂ + k₃
  if j ≤ n then C^j * ∑ i ∈ Finset.range (n-j+1), ∑ h ∈ Finset.range (n-j-i+1),
    axis R D k₁ i * axis R D k₂ h * axis R D k₃ (n-j-i-h)
  else 0

/-- Six times the divided Euler derivative, for 2 ≤ n ≤ 6. After removing
the product of the straight factors, the three-axis logarithm has three pair
terms and one triple term. Its j-th power costs at least 2j in x. For j ≤ 3,
grouping equal terms under axis permutations gives the following expression.
The pair terms include the exponent-six two-axis quotient. -/
def sixDerivative (R D C : A) (n : ℕ) : A :=
  3 * (single R D n + 4 * single R (-D) n - 4 * single R 0 n) +
    (n : A) * (
    6 * (pair R D C 1 n - 2 * pair R 0 (D+C) 1 n) +
    3 * (pair R D C 2 n - 2 * pair R 0 (D+C) 2 n) +
    2 * (pair R D C 3 n - 2 * pair R 0 (D+C) 3 n) -
    4 * triple R D C 1 1 1 n - 6 * triple R D C 2 1 1 n -
    12 * triple R D C 2 2 1 n - 8 * triple R D C 2 2 2 n -
    12 * triple R D C 3 2 1 n)

def lowRow (R D C : A) : ℕ → A
  | 2 => D*C + C^2
  | 3 => C^3
  | 4 => -R*D*C^2 + R*C^3 - D^3*C + D*C^3
  | 5 => R*D^4 + C * (-C^4 + C^3*D + C^3*R + C^2*D^2 - C^2*D*R + C^2*R^2
      + C*D^3 - C*D^2*R + C*D*R^2 + C*R^3 - D^3*R + D*R^3)
  | 6 => -C^3*(R^3 + D^3 + C^3)
  | _ => 0

private def residueError (R D C : A) : ℕ → A
  | 2 => -C^2 - 3*C*D - 3*D^2 - 2*D*R
  | 3 => -C^3 - 2*C^2*D - 2*C^2*R - 8*C*D*R - D^3 - 14*D^2*R - 3*D*R^2
  | 4 => -2*C^4 - 3*C^3*D - 3*C^3*R - 4*C^2*D^2 - 13*C^2*D*R - 4*C^2*R^2 - 5*C*D^3 - 16*C*D*R^2 -
      3*D^4 - 12*D^3*R - 38*D^2*R^2 - 4*D*R^3
  | 5 => -3*C^5 + 3*C^4*D - 17*C^4*R - 7*C^3*D^2 - 33*C^3*D*R - 7*C^3*R^2 - 7*C^2*D^3 - 33*C^2*D^2*R
      - 47*C^2*D*R^2 - 7*C^2*R^3 - 53*C*D^3*R - 27*C*D*R^3 - D^5 - 47*D^4*R - 60*D^3*R^2 -
      80*D^2*R^3 - 5*D*R^4
  | 6 => -7*C^6 + 12*C^5*D - 36*C^5*R - 30*C^4*D^2 + 28*C^4*D*R - 74*C^4*R^2 - 13*C^3*D^3 -
      80*C^3*D^2*R - 192*C^3*D*R^2 - 13*C^3*R^3 - 10*C^2*D^4 - 120*C^2*D^3*R - 156*C^2*D^2*R^2 -
      120*C^2*D*R^3 - 10*C^2*R^4 - 8*C*D^5 - 272*C*D^3*R^2 - 40*C*D*R^4 - 3*D^6 - 30*D^5*R -
      318*D^4*R^2 - 200*D^3*R^3 - 145*D^2*R^4 - 6*D*R^5
  | _ => 0

set_option maxHeartbeats 10000000 in
private theorem exactRows (R D C : A) (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 6) :
    sixDerivative R D C n = 6 * (lowRow R D C n + 3 * residueError R D C n) := by
  interval_cases n <;>
    norm_num [sixDerivative, single, pair, triple, axis, lowRow, residueError,
      Finset.sum_range_succ,Nat.choose] <;> ring

end Computation

variable {A K : Type*} [CommRing A] [IsDomain A] [CharZero A] [Field K] [CharP K 3]

/-- Clear the denominator over a characteristic-zero ring, then reduce. -/
theorem row (φ : A →+* K) {R D C δ : A} {n : ℕ} (hl : 2 ≤ n) (hu : n ≤ 6)
    (h : 6 * δ = sixDerivative R D C n) :
    φ δ = lowRow (φ R) (φ D) (φ C) n := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [exactRows R D C n hl hu] at h
  have h' := mul_left_cancel₀ (by norm_num : (6 : A) ≠ 0) h
  rw [h',map_add,map_mul,map_ofNat,h3,zero_mul,add_zero]
  interval_cases n <;> simp only [lowRow,map_add,map_sub,map_mul,map_neg,map_pow]

/-- The pressure side uses the actual integral normalization of the box
pressure. The row at n=2 need only hold under scale equality. -/
theorem strict_of_coefficients (φ : A →+* K) {E : Prop} {R D C : A} {s e : K}
    {δ : ℕ → A} {N : K⟦X⟧}
    (he : e = φ D) (hne : φ R ≠ 0 ∨ φ D ≠ 0 ∨ e ≠ 0 ∨ φ C ≠ 0)
    (hs : s ^ 3 = s) (hstrict : ¬E → s = 0)
    (hδ : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → 6 * δ n = sixDerivative R D C n)
    (ht : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → (n ≠ 2 ∨ E) →
      φ (δ n) = 2 * s * (Pressure.z (2*n) : K))
    (hN : φ C = 0 → φ R = 0 → N = normModel (φ D))
    (hOne : φ C = 0 → φ D = 0 → N = 1)
    (hBelow : ¬E → N = 1) (hEq : E → Target N) :
    ¬E ∧ φ D = 0 ∧ e = 0 ∧ φ C = 0 ∧ φ R ≠ 0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hw (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 6) (hn : n ≠ 2 ∨ E) :
      lowRow (φ R) (φ D) (φ C) n = 2 * s * (Residue.pressure (2*n) : K) := by
    rw [← row φ hl hu (hδ n hl hu), ht n hl hu hn, Euler.z_table_le_twelve _ (by omega)]
  refine limit_strict he hne hs hstrict ?_ ?_ ?_ ?_ ?_ hN hOne hBelow hEq
  · intro hE
    simpa [lowRow,Residue.pressure] using hw 2 le_rfl (by decide) (.inr hE)
  · have h := hw 3 (by decide) (by decide) (.inl (by decide))
    norm_num [lowRow,Residue.pressure] at h
    linear_combination h + 7*s*h3
  · have h := hw 4 (by decide) (by decide) (.inl (by decide))
    norm_num [lowRow,Residue.pressure] at h
    linear_combination h + 83*s*h3
  · intro hC
    have h := hw 5 (by decide) (by decide) (.inl (by decide))
    norm_num [lowRow,Residue.pressure,hC] at h
    linear_combination h + 1100*s*h3
  · have h := hw 6 (by decide) (by decide) (.inl (by decide))
    norm_num [lowRow,Residue.pressure] at h
    linear_combination h + 16029*s*h3

end Turns.Reversal.Straight.Boundary
