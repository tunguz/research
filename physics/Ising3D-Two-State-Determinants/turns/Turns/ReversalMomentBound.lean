import Turns.ReversalMomentEstimate

/-!
# Absolute convergence of the one-axis series and both valuation improvements

Here A denotes the weight-two implicit root, and L is the inactive-axis projection.
The sole input for this estimate is a bound on projected monomials. In particular
no multiplicativity of the projection is needed. The first bound corresponds to
the ideal (q,J) on the two nonconstant terms. The second also gains on A₀.
-/

noncomputable section
namespace Turns.ReversalMoment

open Finset IsUltrametricDist Filter

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {R : Type*} [CommRing R] {A : Root R} {L : R →+ K}

private theorem big_summand {s : Finset ℕ} {f : ℕ → K} {z : ℝ}
    (hz : 0 < z) (hs : z ≤ ‖∑ i ∈ s, f i‖) : ∃ i ∈ s, z ≤ ‖f i‖ := by
  induction s using Finset.induction_on with
  | empty => simp at hs; exact (not_lt.mpr hs hz).elim
  | @insert a s ha ih =>
    rw [sum_insert ha] at hs
    rcases le_max_iff.mp (hs.trans (norm_add_le_max _ _)) with h | h
    · exact ⟨a, mem_insert_self _ _, h⟩
    · obtain ⟨i,hi,hfi⟩ := ih h
      exact ⟨i,mem_insert_of_mem hi,hfi⟩

variable {ρ μ η : ℝ}

/-- The three exponents are the multiplicities of the coefficients of
1, τ and τ² in the weight-two implicit root. -/
def Bound (A : Root R) (L : R →+ K) (ρ μ η : ℝ) : Prop :=
  ∀ a b c : ℕ, ‖L (A.a₀^a * A.a₁^b * A.a₂^c)‖ ≤
    ρ^(2*a+b) * (μ^(b+c) * η^a)

theorem Bound.dominant (hb : Bound A L ρ μ η)
    {k h : ℕ} (hn : 0 < ‖lowerRow A L k h‖) :
    let j := k/2+1+h
    ∃ r u, u ≤ r ∧ r ≤ j ∧ 2*j = k+1+(r+u) ∧
      ‖lowerRow A L k h‖ ≤
        ρ^(k+1) * (‖(j.choose r : K)‖ * μ^r * η^(j-r)) := by
  let j := k/2+1+h
  have hx := le_of_eq (congrArg norm (lowerRow_explicit A L k h))
  dsimp only at hx
  rw [norm_mul] at hx
  have hx' := hx.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K _))
  obtain ⟨r,hr,h₁⟩ := big_summand hn hx'
  obtain ⟨u,hu,h₂⟩ := big_summand hn h₁
  have hr' : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hu' := Nat.lt_succ_iff.mp (mem_range.mp hu)
  split_ifs at h₂ with hs
  · change 2*j = k+1+(r+u) at hs
    refine ⟨r,u,hu',hr',hs,?_⟩
    rw [norm_mul, norm_mul] at h₂
    have he := hb (j-r) (r-u) u
    rw [Nat.sub_add_cancel hu', show 2*(j-r)+(r-u)= k+1 by omega] at he
    have ht := (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K (r.choose u))).trans he
    exact (h₂.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))).trans_eq (by dsimp [j]; ring)
  · rw [norm_zero] at h₂
    exact (not_lt.mpr h₂ hn).elim

/-- The h-tail is bounded by a geometric sequence, including when μ = 0. -/
theorem Bound.geometric (hb : Bound A L ρ μ η)
    (hρ : 0 ≤ ρ) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (k h : ℕ) : ‖lowerRow A L k h‖ ≤ ρ^(k+1) * μ^h := by
  rcases (norm_nonneg (lowerRow A L k h)).eq_or_lt with hz | hz
  · rw [← hz]; exact mul_nonneg (pow_nonneg hρ _) (pow_nonneg hμ _)
  obtain ⟨r,u,hu,_,he,ht⟩ := hb.dominant hz
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ _))
  refine le_trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg _) (pow_nonneg hμ _)) (pow_le_one₀ hη hη')) ?_
  refine le_trans (mul_le_of_le_one_left (pow_nonneg hμ _) (norm_natCast_le_one K _)) ?_
  exact pow_le_pow_of_le_one hμ hμ' (by omega)

variable [CompleteSpace K]

/-- The infinite lower expression in the manuscript. -/
def lower (A : Root R) (L : R →+ K) (k : ℕ) : K :=
  ∑' h, lowerRow A L k h

theorem Bound.hasSum (hb : Bound A L ρ μ η)
    (hρ : 0 ≤ ρ) (hμ : 0 ≤ μ) (hμ' : μ < 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (k : ℕ) : HasSum (lowerRow A L k) (lower A L k) :=
  (Summable.of_norm_bounded ((summable_geometric_of_lt_one hμ hμ').mul_left (ρ^(k+1)))
    (hb.geometric hρ hμ hμ'.le hη hη' k)).hasSum

/-- First valuation improvement, valid simultaneously over all positive multiples. -/
theorem Bound.three_indices [CharZero K] (hb : Bound A L ρ μ 1)
    (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hμ' : μ < 1) (h3 : ‖(3 : K)‖ < 1) :
    ∀ᶠ t : ℕ in atTop, ∀ M : ℕ, 0 < M → 3^t ∣ M →
      ‖lower A L (2*M-2)‖ < ρ^(2*M) := by
  filter_upwards [uniform_binomial h3 hρ hμ hμ'] with t ht M hm hM
  apply Leading.norm_sum_lt (pow_pos hρ _) (hb.hasSum hρ.le hμ hμ' zero_le_one le_rfl _)
  intro h
  rcases (norm_nonneg (lowerRow A L (2*M-2) h)).eq_or_lt with hz | hz
  · rw [← hz]; exact pow_pos hρ _
  obtain ⟨r,u,hu,_,he,ha⟩ := hb.dominant hz
  rw [one_pow, mul_one, show (2*M-2)/2+1+h=M+h by omega] at ha
  refine ha.trans_lt ?_
  have ht' := ht M h r hM (by omega) (by omega)
  exact (mul_lt_mul_of_pos_left ht' (pow_pos hρ (2*M-2+1))).trans_eq
    (by rw [← pow_succ, show 2*M-2+1+1=2*M by omega])

/-- After the first two residues vanish, all three root coefficients gain.
The resulting strict inequality holds for every sufficiently large k. -/
theorem Bound.tail (hb : Bound A L ρ μ μ)
    (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hμ' : μ < 1) :
    ∀ᶠ k : ℕ in atTop, ‖lower A L k‖ < ρ^(k+2) := by
  obtain ⟨B,hB⟩ := exists_pow_lt_of_lt_one hρ hμ'
  filter_upwards [eventually_ge_atTop (2*B)] with k hk
  apply Leading.norm_sum_lt (pow_pos hρ _) (hb.hasSum hρ.le hμ hμ' hμ hμ'.le _)
  intro h
  rcases (norm_nonneg (lowerRow A L k h)).eq_or_lt with hz | hz
  · rw [← hz]; exact pow_pos hρ _
  obtain ⟨r,u,_,hr,_,ha⟩ := hb.dominant hz
  rw [mul_assoc ‖_‖, ← pow_add, Nat.add_sub_of_le hr] at ha
  refine ha.trans_lt ?_
  rw [show k+2=k+1+1 by omega, pow_succ ρ (k+1)]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos hρ _)
  exact (mul_le_of_le_one_left (pow_nonneg hμ _) (norm_natCast_le_one K _)).trans_lt
    ((pow_le_pow_of_le_one hμ hμ'.le (by omega)).trans_lt hB)

end Turns.ReversalMoment

