import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Homogeneous elimination for the axis-pair models

The inputs are the grouped constant-term formulas of `axis.py` and `axis_mixed.py`.
The variables have weights (1,2,4,6,3,2) in the uniform case and (1,2,2,4,3,2)
in the mixed case, in the order (a,x,y,z,d,H). The reduction solves the sixth
equation for z in the first case and for d² in the second. All calculations are
over ℚ, and the no-match implication works over any characteristic-zero field.

The large coefficient identities are hypotheses. The combination lemma specifies
the coefficientwise check needed to prove the ideal memberships independently of
any modular pivot choice or matrix rank claim.
-/

namespace Turns.Axis

noncomputable section

open MvPolynomial

/-- Uniform signs (s,s,s) or mixed signs (s,-s,-s). -/
inductive Pattern
  | uniform | mixed
  deriving DecidableEq

inductive Var
  | a | x | y | z | d | H
  deriving DecidableEq

abbrev Poly := MvPolynomial Var ℚ

open Var

/-- Constant term for one axis, without its straight factor a^(2j-k). -/
def singleMoment (s : ℚ) (k j : ℕ) : ℚ :=
  if j = 0 then if k = 0 then 1 else 0
  else ∑ r ∈ Finset.Ico 1 k, s^(k-r) * k.choose r *
    (j-1).choose (r-1) * (j-1).choose (k-r-1)

/-- Convolution of the three independent axes. -/
def jointMoment (b : Pattern) (s : ℚ) (k₁ k₂ k₃ j : ℕ) : ℚ :=
  let t := if b = .uniform then s else -s
  ∑ i ∈ Finset.range (j+1), ∑ l ∈ Finset.range (j-i+1),
    singleMoment s k₁ i * singleMoment t k₂ l * singleMoment t k₃ (j-i-l)

/-- Power sums on the three edge letters for the uniform family. -/
def powerThree : ℕ → Poly
  | 0 => 3
  | 1 => X x
  | 2 => X x ^ 2 - 2 * X y
  | n+3 => X x * powerThree (n+2) - X y * powerThree (n+1) + X z * powerThree n

/-- Power sums on the interchangeable pair for the mixed family. -/
def powerTwo : ℕ → Poly
  | 0 => 2
  | 1 => X y
  | n+2 => X y * powerTwo (n+1) - X z * powerTwo n

/-- Sum over distinct permutations of a representative exponent tuple. -/
def orbitSum (b : Pattern) (u v w : ℕ) : Poly :=
  match b with
  | .uniform =>
    let i := u-w
    let j := v-w
    let μ : ℚ := if i = 0 ∧ j = 0 then 6 else if i = j ∨ j = 0 then 2 else 1
    C μ⁻¹ * X z ^ w * (powerThree i * powerThree j - powerThree (i+j))
  | .mixed =>
    C (if v = w then 1/2 else 1) * X x ^ u * X z ^ w * powerTwo (v-w)

/-- Grouped expansion of the logarithm at even order n. -/
def groupedLog (b : Pattern) (s : ℚ) (n : ℕ) : Poly :=
  ∑ u ∈ Finset.range (n/2+1),
  ∑ v ∈ Finset.range ((if b = .uniform then min u (n/2-u) else n/2-u)+1),
  ∑ w ∈ Finset.range (min v (n/2-u-v)+1),
  ∑ h ∈ Finset.range ((n-2*(u+v+w))/3+1),
    if u+v+w+h = 0 then 0 else
    let m := u+v+w+h
    let c := jointMoment b s (v+w+h) (w+u+h) (u+v+h) (n/2)
    let f := -c * (m-1).factorial /
      ((u.factorial : ℚ) * v.factorial * w.factorial * h.factorial)
    C f * X a ^ (n-2*m-h) * X d ^ h * orbitSum b u v w

/-- The fourth-order logarithm equals -2 times this polynomial. -/
def obstruction : Pattern → Poly
  | .uniform => X x ^ 2 - 2 * X y
  | .mixed => X x ^ 2 - X y ^ 2 + 2 * X z

def fourth (b : Pattern) : Poly := -2 * obstruction b

/-- Part of the sixth order independent of the term being eliminated. -/
def sixthRest (b : Pattern) (s : ℚ) : Poly :=
  2 * X a ^ 2 * fourth b - C s *
    (match b with
     | .uniform => 4 * X d ^ 2
     | .mixed => 16 * X x * X z)

def pivotTerm : Pattern → Poly
  | .uniform => X z
  | .mixed => X d ^ 2

def pivotScale (b : Pattern) (s : ℚ) : ℚ := (if b = .uniform then 16 else 4) * s

/-- Low-order formulas and higher grouped coefficients, for even orders 4 to 22. -/
def axisLog (b : Pattern) (s : ℚ) (n : ℕ) : Poly :=
  if n = 4 then fourth b
  else if n = 6 then sixthRest b s - C (pivotScale b s) * pivotTerm b
  else groupedLog b s n

/-- Input pressure data for the finite comparison. Only even orders 4 to 22 are used. -/
def axisPressure : ℕ → ℚ
  | 4 => 3
  | 6 => 22
  | 8 => 375/2
  | 10 => 1980
  | 12 => 24044
  | 14 => 319170
  | 16 => 18059031/4
  | 18 => 201010408/3
  | 20 => 5162283633/5
  | 22 => 16397040750
  | _ => 0

def equation (b : Pattern) (s : ℚ) (n : ℕ) : Poly :=
  axisLog b s n - C (axisPressure n / 3) * X H ^ (n/2-2) * fourth b

def replacement (b : Pattern) (s : ℚ) : Poly :=
  C (pivotScale b s)⁻¹ * (sixthRest b s - C (22/3) * X H * fourth b)

/-- Solve the linear equation in z, or replace every d^k by d^(k mod 2) (d²)^(k/2)
using the solved expression for d². -/
def reduceEquation (b : Pattern) (s : ℚ) (p : Poly) : Poly :=
  match b with
  | .uniform => aeval (fun i => if i = z then replacement .uniform s else X i) p
  | .mixed =>
    ∑ m ∈ p.support, C (p.coeff m) * ∏ i ∈ m.support,
      if i = d then X d ^ (m i % 2) * replacement .mixed s ^ (m i / 2) else X i ^ m i

variable {K : Type*} [Field K] [CharZero K]

/-- Elementary symmetric specialization of the three-letter recursion. -/
theorem powerThree_eval (v : Var → K) (P Q R : K)
    (hx : v x = P+Q+R) (hy : v y = P*Q+Q*R+R*P) (hz : v z = P*Q*R) (n : ℕ) :
    aeval v (powerThree n) = P^n + Q^n + R^n := by
  induction n using powerThree.induct with
  | case1 => simp only [powerThree, map_ofNat, pow_zero]; ring
  | case2 => simp [powerThree, hx]
  | case3 => simp [powerThree, hx, hy]; ring
  | case4 n ih₁ ih₂ ih₃ =>
    rw [powerThree]
    simp only [map_add, map_sub, map_mul, aeval_X, hx, hy, hz, ih₁, ih₂, ih₃, pow_succ]
    ring

/-- Elementary symmetric specialization of the two-letter recursion. -/
theorem powerTwo_eval (v : Var → K) (Q R : K)
    (hy : v y = Q+R) (hz : v z = Q*R) (n : ℕ) :
    aeval v (powerTwo n) = Q^n + R^n := by
  induction n using powerTwo.induct with
  | case1 => simp only [powerTwo, map_ofNat, pow_zero]; ring
  | case2 => simp [powerTwo, hy]
  | case3 n ih₁ ih₂ =>
    rw [powerTwo]
    simp only [map_sub, map_mul, aeval_X, hy, hz, ih₁, ih₂, pow_succ]
    ring

omit [CharZero K] in
/-- Removing the diagonal terms from the product of two power sums leaves
the six ordered pairs. Multiplication by the common power restores exponent w. -/
private theorem six_terms (P Q R : K) (u t w : ℕ) (hu : w ≤ u) (ht : w ≤ t) :
    (P*Q*R)^w *
      ((P^(u-w) + Q^(u-w) + R^(u-w)) * (P^(t-w) + Q^(t-w) + R^(t-w)) -
        (P^(u-w+(t-w)) + Q^(u-w+(t-w)) + R^(u-w+(t-w)))) =
    P^u*Q^t*R^w + P^u*Q^w*R^t + P^t*Q^u*R^w + P^w*Q^u*R^t +
    P^t*Q^w*R^u + P^w*Q^t*R^u := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  simp only [Nat.add_sub_cancel_left, pow_add, mul_pow]
  ring

/-- In the uniform case the multiplicity is six, two, or one according to
which of the three sorted exponents coincide. -/
theorem orbitSum_uniform (v : Var → K) (P Q R : K)
    (hx : v x = P+Q+R) (hy : v y = P*Q+Q*R+R*P) (hz : v z = P*Q*R)
    {u t w : ℕ} (hu : t ≤ u) (ht : w ≤ t) :
    aeval v (orbitSum .uniform u t w) =
    if u = t then
      if t = w then P^u*Q^t*R^w
      else P^u*Q^t*R^w + P^u*Q^w*R^t + P^w*Q^u*R^t
    else if t = w then P^u*Q^t*R^w + P^t*Q^u*R^w + P^w*Q^t*R^u
    else P^u*Q^t*R^w + P^u*Q^w*R^t + P^t*Q^u*R^w + P^w*Q^u*R^t +
      P^t*Q^w*R^u + P^w*Q^t*R^u := by
  simp only [orbitSum, map_mul, aeval_C, map_pow, aeval_X, hz, map_sub,
    powerThree_eval v P Q R hx hy hz]
  rw [mul_assoc, six_terms P Q R u t w (ht.trans hu) ht]
  split_ifs <;> first | omega | (subst_vars; norm_num)
  all_goals ring

/-- In the mixed case only the last two letters may be interchanged. -/
theorem orbitSum_mixed (v : Var → K) (P Q R : K)
    (hx : v x = P) (hy : v y = Q+R) (hz : v z = Q*R)
    {u t w : ℕ} (ht : w ≤ t) :
    aeval v (orbitSum .mixed u t w) =
    if t = w then P^u*Q^t*R^w else P^u*Q^t*R^w + P^u*Q^w*R^t := by
  simp only [orbitSum, map_mul, aeval_C, map_pow, aeval_X, hx, hz,
    powerTwo_eval v Q R hy hz]
  split
  · subst t
    norm_num [mul_pow]
    ring
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [Nat.add_sub_cancel_left, pow_add, mul_pow, map_one]
    ring

theorem replacement_correct {b : Pattern} {s : ℚ} (hs : s ≠ 0) (v : Var → K)
    (he : aeval v (equation b s 6) = 0) :
    aeval v (replacement b s) = aeval v (pivotTerm b) := by
  have hp : pivotScale b s ≠ 0 := by
    unfold pivotScale
    split <;> exact mul_ne_zero (by norm_num) hs
  have h : (algebraMap ℚ K) (pivotScale b s) ≠ 0 := (map_ne_zero _).mpr hp
  norm_num [equation, axisLog, axisPressure] at he
  rw [replacement, map_mul, aeval_C, map_inv₀]
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel_left₀ h]
  norm_num
  rw [sub_right_comm] at he
  exact sub_eq_zero.mp he

theorem reduceEquation_correct {b : Pattern} {s : ℚ} (hs : s ≠ 0) (v : Var → K)
    (he : aeval v (equation b s 6) = 0) (p : Poly) :
    aeval v (reduceEquation b s p) = aeval v p := by
  have hr := replacement_correct hs v he
  cases b with
  | uniform =>
    simp only [pivotTerm, aeval_X] at hr
    rw [reduceEquation, comp_aeval_apply]
    have e : (fun i : Var => aeval v (if i = z then replacement .uniform s else X i)) = v := by
      funext i
      split
      · subst i
        exact hr
      · exact aeval_X _ _
    rw [e]
  | mixed =>
    simp only [pivotTerm, map_pow, aeval_X] at hr
    rw [reduceEquation, map_sum, aeval_def v p, eval₂_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_C, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    split
    · subst i
      rw [map_mul, map_pow, map_pow, aeval_X, hr, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [map_pow, aeval_X]

/-- Polynomial generators before the verifier clears scalar denominators. For the
mixed signs we take both reduced E_n and reduced d E_n. -/
def generators (b : Pattern) (s : ℚ) (N : ℕ) : Set Poly :=
  {p | ∃ n k : ℕ, 8 ≤ n ∧ n ≤ N ∧ Even n ∧ k ≤ (if b = .uniform then 0 else 1) ∧
    p = reduceEquation b s (X d ^ k * equation b s n)}

/-- The target has weighted degree D for the even certificate degrees in use. -/
def target (b : Pattern) (D : ℕ) : Poly := X H ^ (D/2-2) * obstruction b

def Certificate (b : Pattern) (s : ℚ) (N D : ℕ) : Prop :=
  target b D ∈ Ideal.span (generators b s N)

/-- A check of all monomial coordinates proves a certificate. Row factors may
include monomials, denominator clearing, and integer multipliers. No assumption
on linear independence or the method for finding the multipliers is needed. -/
theorem certificate_of_coefficients {b : Pattern} {s : ℚ} {N D : ℕ}
    {ι : Type*} (rows : Finset ι) (factor gen : ι → Poly)
    (hg : ∀ i ∈ rows, gen i ∈ generators b s N)
    {den : ℚ} (hd : den ≠ 0)
    (check : ∀ m, (∑ i ∈ rows, (factor i * gen i).coeff m) = den * (target b D).coeff m) :
    Certificate b s N D := by
  have he : ∑ i ∈ rows, factor i * gen i = C den * target b D := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_sum, coeff_C_mul]
    exact check m
  let I := Ideal.span (generators b s N)
  have hsum : (∑ i ∈ rows, factor i * gen i) ∈ I :=
    I.sum_mem fun i hi => I.mul_mem_left _ (Ideal.subset_span (hg i hi))
  rw [he] at hsum
  have h := I.mul_mem_left (C den⁻¹) hsum
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul] at h

/-- Sparse version for a finite integer check. The coordinate set may be much
smaller than the full degree slice if it contains the support of every row and
the target. This also justifies the parity restrictions in the mixed calculation. -/
theorem certificate_of_integer_rows {b : Pattern} {s : ℚ} {N D : ℕ}
    {ι : Type*} (rows : Finset ι) (coords : Finset (Var →₀ ℕ)) (factor gen : ι → Poly)
    (hg : ∀ i ∈ rows, gen i ∈ generators b s N)
    (hr : ∀ i ∈ rows, (factor i * gen i).support ⊆ coords)
    (ht : (target b D).support ⊆ coords)
    (entry : ι → (Var →₀ ℕ) → ℤ) (rhs : (Var →₀ ℕ) → ℤ)
    (he : ∀ i ∈ rows, ∀ m ∈ coords, (factor i * gen i).coeff m = (entry i m : ℚ))
    (hf : ∀ m ∈ coords, (target b D).coeff m = (rhs m : ℚ))
    {den : ℤ} (hd : den ≠ 0)
    (check : ∀ m ∈ coords, (∑ i ∈ rows, entry i m) = den * rhs m) :
    Certificate b s N D := by
  apply certificate_of_coefficients rows factor gen hg (den := (den : ℚ)) (by exact_mod_cast hd)
  intro m
  by_cases hm : m ∈ coords
  · rw [Finset.sum_congr rfl (fun i hi => he i hi m hm), hf m hm]
    exact_mod_cast check m hm
  · have h₁ : ∀ i ∈ rows, (factor i * gen i).coeff m = 0 := by
      intro i hi
      exact not_ne_iff.mp fun h => hm (hr i hi (mem_support_iff.mpr h))
    have h₂ : (target b D).coeff m = 0 := by
      exact not_ne_iff.mp fun h => hm (ht (mem_support_iff.mpr h))
    rw [Finset.sum_eq_zero h₁, h₂, mul_zero]

/-- Equality with a free outside multiplier for the displayed even-order
coefficient system. H = 1 is the original, inhomogeneous problem. -/
structure Matches (b : Pattern) (s : ℚ) (N : ℕ) (v : Var → K) (ℓ : K) : Prop where
  hH : v H = 1
  coeff : ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n →
    2 * ℓ * aeval v (axisLog b s n) = (axisPressure n : K)

variable {b : Pattern} {s : ℚ} {N D : ℕ} {v : Var → K} {ℓ : K}

theorem Matches.fourth_eq (hm : Matches b s N v ℓ) (hN : 6 ≤ N) :
    2 * ℓ * aeval v (fourth b) = 3 := by
  have h := hm.coeff 4 (by decide) (le_trans (by decide : 4 ≤ 6) hN) (by decide)
  norm_num [axisLog, axisPressure] at h
  exact h

theorem Matches.equation_zero (hm : Matches b s N v ℓ) (hN : 6 ≤ N)
    {n : ℕ} (hl : 4 ≤ n) (hu : n ≤ N) (he : Even n) :
    aeval v (equation b s n) = 0 := by
  have h4 := hm.fourth_eq hN
  have hne : 2 * ℓ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h4
    norm_num at h4
  apply mul_left_cancel₀ hne
  rw [equation, map_sub, map_mul, map_mul, map_pow, aeval_X, hm.hH, one_pow, mul_one,
    mul_sub, hm.coeff n hl hu he, mul_left_comm, h4, mul_zero, aeval_C]
  norm_num

/-- No matching assignment can coexist with a certificate. The sign need only
be nonzero for the elimination step. -/
theorem no_match_of_certificate (hs : s ≠ 0) (hN : 6 ≤ N)
    (hc : Certificate b s N D) (hm : Matches b s N v ℓ) : False := by
  have h6 := hm.equation_zero hN (by decide : 4 ≤ 6) hN (by decide)
  have hker : Ideal.span (generators b s N) ≤ RingHom.ker (aeval v : Poly →ₐ[ℚ] K) := by
    apply Ideal.span_le.mpr
    rintro p ⟨n, k, hn, hn', hn'', _, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [reduceEquation_correct hs v h6, map_mul,
      hm.equation_zero hN (le_trans (by decide : 4 ≤ 8) hn) hn' hn'', mul_zero]
  have ht := RingHom.mem_ker.mp (hker hc)
  rw [target, map_mul, map_pow, aeval_X, hm.hH, one_pow, one_mul] at ht
  have h4 := hm.fourth_eq hN
  rw [fourth, map_mul, ht, mul_zero, mul_zero] at h4
  norm_num at h4

/-- The three uniform and two mixed identities verified outside Lean.
The negative uniform sign has two independent certificates. -/
structure AxisCertificates : Prop where
  uniformPlus : Certificate .uniform 1 18 30
  uniformMinus16 : Certificate .uniform (-1) 16 32
  uniformMinus18 : Certificate .uniform (-1) 18 24
  mixedPlus : Certificate .mixed 1 22 30
  mixedMinus : Certificate .mixed (-1) 22 30

theorem AxisCertificates.no_uniform (hc : AxisCertificates) (hs : s = 1 ∨ s = -1) :
    ¬ Matches .uniform s 18 v ℓ := by
  rcases hs with rfl | rfl
  · exact no_match_of_certificate (by norm_num) (by decide) hc.uniformPlus
  · exact no_match_of_certificate (by norm_num) (by decide) hc.uniformMinus18

theorem AxisCertificates.no_uniform_minus16 (hc : AxisCertificates) :
    ¬ Matches .uniform (-1) 16 v ℓ :=
  no_match_of_certificate (by norm_num) (by decide) hc.uniformMinus16

theorem AxisCertificates.no_mixed (hc : AxisCertificates) (hs : s = 1 ∨ s = -1) :
    ¬ Matches .mixed s 22 v ℓ := by
  rcases hs with rfl | rfl
  · exact no_match_of_certificate (by norm_num) (by decide) hc.mixedPlus
  · exact no_match_of_certificate (by norm_num) (by decide) hc.mixedMinus

end

end Turns.Axis
