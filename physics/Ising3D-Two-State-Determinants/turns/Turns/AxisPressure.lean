import Turns.AxisStraight
import Turns.AxisOrbit
import Turns.AxisLow

/-!
# The projected logarithm and the axis obstruction

Here the four invariants are arbitrary field elements. The formal logarithm
exists even when a turn is singular since the determinant series has constant
coefficient one.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The scalar factor after combining opposite rays. The pair invariants are
ordered as `P = p₂₃`, `Q = p₃₁` and `R = p₁₂`. -/
def axisFactor (a P Q R d : K) (b : Pattern) (s : ℚ) : PowerSeries (AxisRing K) :=
  factor (R1 a b s) (R2 a b s) (R3 a b s)
    (C (embed R)) (C (embed P)) (C (embed Q)) (C (embed d))

@[simp] theorem constantCoeff_axisFactor (a P Q R d : K) (b : Pattern) (s : ℚ) :
    constantCoeff (axisFactor a P Q R d b s) = 1 := by
  simp [axisFactor, factor]
  erw [sub_zero (1 : AxisRing K), sub_zero]

private theorem project_term (a P Q R d : K) (b : Pattern) (s : ℚ) (j u v w h : ℕ) :
    project (algebraMap ℚ (AxisRing K) (logWeight u v w h) *
      (embed P ^ u * embed Q ^ v * embed R ^ w * embed d ^ h) *
      coeff (2*j) (R1 a b s ^ (v+w+h) * R2 a b s ^ (w+u+h) * R3 a b s ^ (u+v+h))) =
      raw a P Q R d b s j u v w h := by
  rw [← embed_rat, ← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, project_embed_mul, project_coeff_runs]
  unfold logWeight raw
  split
  · rw [map_zero, zero_mul, zero_mul]
  · rfl

set_option maxHeartbeats 350000 in
/-- At every even order, the three-variable Laurent constant term of the
logarithm equals the polynomial used to form the two elimination ideals. -/
theorem project_log_factor (a P Q R d : K) (b : Pattern) (s : ℚ) (j : ℕ) :
    project (coeff (2*j) (logOf (axisFactor a P Q R d b s))) =
      MvPolynomial.aeval (axisAssignment a P Q R d b) (groupedLog b s (2*j)) := by
  unfold axisFactor
  erw [coeff_log_factor (S := AxisRing K) (embed P) (embed Q) (embed R) (embed d)
    (R1 a b s) (R2 a b s) (R3 a b s) (by simp) (by simp) (by simp) (2*j)]
  refine Eq.trans ?_ (sum_raw a P Q R d b s j)
  rw [map_sum]
  apply sum_congr rfl
  intro m _
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  exact project_term a P Q R d b s j (k 0) (k 1) (k 2) (k 3)

private theorem logOf_mul_sq {S : Type*} [CommRing S] [Algebra ℚ S]
    (f g : S⟦X⟧) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g^2) = logOf f + (logOf g + logOf g) := by
  rw [sq, logOf_mul _ _ hf (by rw [map_mul, hg, one_mul]), logOf_mul _ _ hg hg]

/-- The six scalar straight factors contribute zero. The square accounts
for the factor two multiplying each logarithmic coefficient. -/
theorem project_log_determinant (a P Q R d : K) (b : Pattern) (s : ℚ) (j : ℕ) :
    project (coeff (2*j) (logOf (straightDetSeries a * axisFactor a P Q R d b s ^ 2))) =
      2 * MvPolynomial.aeval (axisAssignment a P Q R d b) (groupedLog b s (2*j)) := by
  erw [logOf_mul_sq (straightDetSeries a) (axisFactor a P Q R d b s) (by simp) (by simp)]
  simp only [map_add]
  exact (congrArg₂ (· + ·) (project_log_straight a (2*j))
    (congrArg₂ (· + ·) (project_log_factor a P Q R d b s j)
      (project_log_factor a P Q R d b s j))).trans (by rw [zero_add]; exact (two_mul _).symm)

/-- Comparison of the even pressure coefficients used in the certificate. -/
def PressureMatch (T : PowerSeries (AxisRing K)) (ℓ : K) (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n →
    ℓ * project (coeff n (logOf T)) = (axisPressure n : K)

/-- A single ideal membership rules out the full projected logarithm for
every choice of the four invariants and the outside multiplier. -/
theorem no_pressure_match {b : Pattern} {s : ℚ} {N D : ℕ}
    (hs : s = 1 ∨ s = -1) (hN : 6 ≤ N) (hc : Certificate b s N D)
    (a P Q R d ℓ : K) :
    ¬ PressureMatch (straightDetSeries a * axisFactor a P Q R d b s ^ 2) ℓ N := by
  intro hm
  apply no_match_grouped hs hN hc (axisAssignment a P Q R d b) rfl ℓ
  intro n hl hu hn
  have hm' := hm n hl hu hn
  obtain ⟨j, rfl⟩ := hn
  rw [← two_mul] at hm' ⊢
  rw [project_log_determinant, ← mul_assoc, mul_comm ℓ] at hm'
  exact hm'

end Turns.Axis
