import Turns.AxisMoments
import Turns.AxisGroup

/-!
# Grouping the multinomial logarithm by axis permutations

For uniform signs the first three multiplicities admit all permutations.
For mixed signs only the last two pair multiplicities may be exchanged.
Repeated exponents contribute only once per distinct arrangement.
-/

noncomputable section

namespace Turns.Axis

open MvPolynomial Finset

variable {K : Type*} [Field K] [CharZero K]

/-- The three pair invariants are ordered as P = p₂₃, Q = p₃₁, R = p₁₂.
For mixed signs P is the pair joining the two equal signs. -/
def axisAssignment (a P Q R d : K) (b : Pattern) : Var → K
  | .a => a
  | .d => d
  | .H => 1
  | .x => if b = .uniform then P + Q + R else P
  | .y => if b = .uniform then P*Q + Q*R + R*P else Q+R
  | .z => if b = .uniform then P*Q*R else Q*R

/-- Contribution to the logarithm in degree 2j before grouping permutations.
The zero multiplicity tuple is excluded since the logarithm starts at power one. -/
def raw (a P Q R d : K) (b : Pattern) (s : ℚ) (j u v w h : ℕ) : K :=
  if u+v+w+h = 0 then 0 else
  algebraMap ℚ K (-((u+v+w+h-1).factorial : ℚ) /
    ((u.factorial : ℚ) * v.factorial * w.factorial * h.factorial)) *
    (P^u * Q^v * R^w * d^h) *
    (a^(2*j-((v+w+h)+(w+u+h)+(u+v+h))) *
      algebraMap ℚ K (jointMoment b s (v+w+h) (w+u+h) (u+v+h) j))

/-- The part depending only on the orbit of the three pair multiplicities. -/
private def orbitWeight (a d : K) (b : Pattern) (s : ℚ) (j u v w h : ℕ) : K :=
  if u+v+w+h = 0 then 0 else
  algebraMap ℚ K (-jointMoment b s (v+w+h) (w+u+h) (u+v+h) j *
    (u+v+w+h-1).factorial / ((u.factorial : ℚ)*v.factorial*w.factorial*h.factorial)) *
    a^(2*j-2*(u+v+w+h)-h) * d^h

private theorem raw_eq (a P Q R d : K) (b : Pattern) (s : ℚ) (j u v w h : ℕ) :
    raw a P Q R d b s j u v w h =
      orbitWeight a d b s j u v w h * (P^u*Q^v*R^w) := by
  unfold raw orbitWeight
  split
  · rw [zero_mul]
  · rw [show 2*j-((v+w+h)+(w+u+h)+(u+v+h)) = 2*j-2*(u+v+w+h)-h by omega]
    simp only [div_eq_mul_inv, map_mul, map_neg]
    ring

private theorem orbitWeight_swap_last (a d : K) (b : Pattern) (s : ℚ)
    (j u v w h : ℕ) :
    orbitWeight a d b s j u v w h = orbitWeight a d b s j u w v h := by
  unfold orbitWeight
  rw [jointMoment_swap_last b s (v+w+h) (w+u+h) (u+v+h) j,
      show ((u.factorial : ℚ) * v.factorial * w.factorial) =
        u.factorial * (w.factorial : ℚ) * v.factorial by ring]
  simp only [add_comm, add_left_comm]

private theorem orbitWeight_swap_first (a d : K) (s : ℚ) (j u v w h : ℕ) :
    orbitWeight a d .uniform s j u v w h = orbitWeight a d .uniform s j v u w h := by
  unfold orbitWeight
  rw [jointMoment_swap_first s (v+w+h) (w+u+h) (u+v+h) j,
      mul_comm (u.factorial : ℚ) (v.factorial : ℚ)]
  simp only [add_comm, add_left_comm]

private theorem raw_short (a P Q R d : K) (b : Pattern) (s : ℚ)
    (j u v w h : ℕ) (hlt : 2*j < 2*(u+v+w)+3*h) :
    raw a P Q R d b s j u v w h = 0 := by
  have hz := jointMoment_short b s (show 2*j < (v+w+h)+(w+u+h)+(u+v+h) by omega)
  simp [raw, hz]

/-- The coefficient of a sorted representative multiplies exactly the
specialization of its orbit polynomial. -/
private theorem distinctSum_raw (a P Q R d : K) (b : Pattern) (s : ℚ)
    (j u v w h : ℕ) (hu : b = .uniform → v ≤ u) (hv : w ≤ v) :
    distinctSum b (raw a P Q R d b s j) u v w h =
      orbitWeight a d b s j u v w h *
        aeval (axisAssignment a P Q R d b) (orbitSum b u v w) := by
  cases b with
  | uniform =>
    rw [orbitSum_uniform _ P Q R rfl rfl rfl (hu rfl) hv]
    have h₁ := orbitWeight_swap_first a d s j u v w h
    have h₂ := orbitWeight_swap_last a d .uniform s j u v w h
    have h₃ := h₂.trans (orbitWeight_swap_first a d s j u w v h)
    have h₄ := h₁.trans (orbitWeight_swap_last a d .uniform s j v u w h)
    have h₅ := h₄.trans (orbitWeight_swap_first a d s j v w u h)
    simp only [distinctSum, raw_eq, ← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← mul_add]
    split_ifs <;> rfl
  | mixed =>
    rw [orbitSum_mixed _ P Q R rfl rfl rfl hv]
    have h₂ := orbitWeight_swap_last a d .mixed s j u v w h
    simp only [distinctSum, raw_eq, ← h₂, ← mul_add]
    split_ifs <;> rfl

/-- The full four-letter multinomial sum, with zero-length and impossible-length
terms removed, evaluates to the verifier's grouped polynomial for either pattern. -/
theorem sum_raw (a P Q R d : K) (b : Pattern) (s : ℚ) (j : ℕ) :
    (∑ m ∈ range (2*j+1), ∑ f ∈ piAntidiag (univ : Finset (Fin 4)) m,
      raw a P Q R d b s j (f 0) (f 1) (f 2) (f 3)) =
      aeval (axisAssignment a P Q R d b) (groupedLog b s (2*j)) := by
  rw [sum_piAntidiag_grouped b (2*j) _ (raw_short a P Q R d b s j), groupedLog]
  simp only [map_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v hv =>
    sum_congr rfl fun w hw => sum_congr rfl fun h _ => ?_
  have huv : b = .uniform → v ≤ u := by
    intro hb
    simp only [hb, ↓reduceIte, mem_range] at hv
    omega
  have hvw : w ≤ v := by
    rw [mem_range] at hw
    omega
  rw [distinctSum_raw a P Q R d b s j u v w h huv hvw]
  unfold orbitWeight
  split
  · rw [zero_mul, map_zero]
  · rw [show 2*j/2 = j by omega]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rfl

end Turns.Axis
