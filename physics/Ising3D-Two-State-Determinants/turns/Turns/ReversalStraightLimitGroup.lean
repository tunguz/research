import Turns.ReversalStraightLimitFactors

/-!
# From the derivative of the limiting determinant to the five rows

The phase averages required by this step are stated explicitly in Moments.
The truncation, logarithmic weights and all multinomial coefficients
are checked before reduction.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open Walk PowerSeries LaurentNorm
variable {A : Type*} [CommRing A]

structure Moments (r D c : A) (n : ℕ) : Prop where
  one : ∀ i, coeff (2*n) (V (L r D i)) = single (r^2) D n
  two : ∀ i j, i ≠ j → ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    origin (2*n) ((alpha r D c i)^k * (alpha r D c j)^k) = pair (r^2) D c k n
  three : ∀ i j l, i ≠ j → j ≠ l → i ≠ l →
    ∀ k a b : ℕ, 1 ≤ k → k ≤ 3 → 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 →
    origin (2*n) ((alpha r D c i)^k * (alpha r D c j)^a * (alpha r D c l)^b) =
      triple (r^2) D c k a b n

def pairLog (R D c : A) (n : ℕ) :=
  6 * pair R D c 1 n + 3 * pair R D c 2 n + 2 * pair R D c 3 n

def tripleLog (R D c : A) (n : ℕ) :=
  12 * triple R D c 1 1 1 n + 18 * triple R D c 2 1 1 n +
  36 * triple R D c 2 2 1 n + 24 * triple R D c 2 2 2 n +
  36 * triple R D c 3 2 1 n

variable {r D c : A} {n : ℕ}

theorem Moments.pairLog_eq (h : Moments r D c n) :
    origin (2*n) (log3 (alpha r D c 0 * alpha r D c 1)) = pairLog (r^2) D c n := by
  have h1 := h.two 0 1 (by decide) 1 le_rfl (by decide)
  rw [pow_one,pow_one] at h1
  rw [log3,map_add,map_add,origin_num,origin_num,origin_num,mul_pow,mul_pow,h1,
    h.two 0 1 (by decide) 2 (by decide) (by decide),h.two 0 1 (by decide) 3 (by decide) le_rfl]
  rfl

theorem Moments.tripleLog_eq (h : Moments r D c n) (hn : n ≤ 6) :
    origin (2*n) (log3 (Z (alpha r D c))) = 3 * pairLog (r^2) D c n +
      tripleLog (r^2) D c n := by
  rw [log3_Z r D c (by omega)]
  let x := alpha r D c
  have he : 6 * U x + 12 * W x + 3 * (U x)^2 + 12 * (U x * W x) +
      12 * (W x)^2 + 2 * (U x)^3 =
      6 * (x 0^1 * x 1^1) +
      6 * (x 0^1 * x 2^1) +
      6 * (x 1^1 * x 2^1) +
      3 * (x 0^2 * x 1^2) +
      3 * (x 0^2 * x 2^2) +
      3 * (x 1^2 * x 2^2) +
      2 * (x 0^3 * x 1^3) +
      2 * (x 0^3 * x 2^3) +
      2 * (x 1^3 * x 2^3) +
      12 * (x 0^1 * x 1^1 * x 2^1) +
      6 * (x 0^2 * x 1^1 * x 2^1) +
      6 * (x 1^2 * x 0^1 * x 2^1) +
      6 * (x 2^2 * x 0^1 * x 1^1) +
      12 * (x 0^2 * x 1^2 * x 2^1) +
      12 * (x 0^2 * x 2^2 * x 1^1) +
      12 * (x 1^2 * x 2^2 * x 0^1) +
      24 * (x 0^2 * x 1^2 * x 2^2) +
      6 * (x 0^3 * x 1^2 * x 2^1) +
      6 * (x 0^3 * x 2^2 * x 1^1) +
      6 * (x 1^3 * x 0^2 * x 2^1) +
      6 * (x 1^3 * x 2^2 * x 0^1) +
      6 * (x 2^3 * x 0^2 * x 1^1) +
      6 * (x 2^3 * x 1^2 * x 0^1) := by
    unfold U W; ring
  rw [he]
  unfold x
  simp only [map_add]
  repeat rw [origin_num]
  simp only [
    h.two 0 1 (by decide) 1 (by decide) (by decide),
    h.two 0 2 (by decide) 1 (by decide) (by decide),
    h.two 1 2 (by decide) 1 (by decide) (by decide),
    h.two 0 1 (by decide) 2 (by decide) (by decide),
    h.two 0 2 (by decide) 2 (by decide) (by decide),
    h.two 1 2 (by decide) 2 (by decide) (by decide),
    h.two 0 1 (by decide) 3 (by decide) (by decide),
    h.two 0 2 (by decide) 3 (by decide) (by decide),
    h.two 1 2 (by decide) 3 (by decide) (by decide),
    h.three 0 1 2 (by decide) (by decide) (by decide) 1 1 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 0 1 2 (by decide) (by decide) (by decide) 2 1 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 1 0 2 (by decide) (by decide) (by decide) 2 1 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 2 0 1 (by decide) (by decide) (by decide) 2 1 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 0 1 2 (by decide) (by decide) (by decide) 2 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 0 2 1 (by decide) (by decide) (by decide) 2 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 1 2 0 (by decide) (by decide) (by decide) 2 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 0 1 2 (by decide) (by decide) (by decide) 2 2 2  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 0 1 2 (by decide) (by decide) (by decide) 3 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 0 2 1 (by decide) (by decide) (by decide) 3 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 1 0 2 (by decide) (by decide) (by decide) 3 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 1 2 0 (by decide) (by decide) (by decide) 3 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 2 0 1 (by decide) (by decide) (by decide) 3 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h.three 2 1 0 (by decide) (by decide) (by decide) 3 2 1  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  unfold pairLog tripleLog
  ring

private theorem coeff_num {k : ℕ} [k.AtLeastTwo] (i : ℕ) (P : A⟦X⟧) :
    coeff i (OfNat.ofNat k * P) = OfNat.ofNat k * coeff i P := by
  simpa only [Nat.cast_ofNat] using (coeff_natCast_mul (φ := P) (a := OfNat.ofNat k) (n := i))

/-- On the x-scale the degree n row equals bond degree 2n. -/
theorem LimitNorm.row [IsDomain A] [CharZero A] {N H : A⟦X⟧} (h : LimitNorm r D c N)
    (hN : constantCoeff N = 1) (hH : H * N = X * PowerSeries.derivative N)
    (hn : n ≤ 6) (hD : Moments r D c n) (h0 : Moments r 0 (c+D) n)
    (hm : coeff (2*n) (V (L r (-D) 0)) = single (r^2) (-D) n) :
    coeff (2*n) H = sixDerivative (r^2) D c n := by
  have h1 := congrArg (coeff (2*n)) (h.derivative hN hH)
  have h2 := V_P2 r D c (show 2*n ≤ 12 by omega)
  have h3 := V_P3 r D c (show 2*n ≤ 12 by omega)
  have h4 := V_P2 r 0 (c+D) (show 2*n ≤ 12 by omega)
  simp only [map_add] at h1
  repeat rw [coeff_num] at h1
  simp only [map_add,hD.one,h0.one,hm,hD.pairLog_eq,h0.pairLog_eq,
    hD.tripleLog_eq hn,Nat.cast_mul,Nat.cast_ofNat] at h1 h2 h3 h4
  apply mul_left_cancel₀ (by norm_num : (6 : A) ≠ 0)
  rw [add_comm c D] at h1 h4
  unfold sixDerivative
  unfold pairLog at h2 h3 h4
  unfold tripleLog at h3
  linear_combination 6 * h1 - 6 * h2 + h3 + 6 * h4

end Turns.Reversal.Straight.Boundary
