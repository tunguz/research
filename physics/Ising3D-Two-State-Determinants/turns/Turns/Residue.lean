import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Residues of the cyclic family

Sections 2–3 of `research/directional_turns/cyclic.md`. We take the reduced walk
polynomials and the 18 ideal memberships as inputs. The proofs apply to points
over any field of characteristic three. For the exceptional point we derive the
logarithmic derivative from the two linear factors by extracting Laurent
constant terms. The integer norm is specified by this derivative and its
constant term. Every coefficient through degree 36 is then forced.
-/

namespace Turns.Residue

/-- Numerator of the divided order-18 target, with z₁₈ = 100505204 and z₆ = 11. -/
def targetNumerator (q : ℤ) : ℤ := q * 100505204 - (q * 11) ^ 3

def dividedTarget (q : ℤ) : ℤ := targetNumerator q / 3

private theorem numerator_congr {q r m : ℤ} (h : q ≡ r [ZMOD m]) :
    targetNumerator q ≡ targetNumerator r [ZMOD m] :=
  (h.mul_right 100505204).sub ((h.mul_right 11).pow 3)

theorem targetNumerator_dvd (q : ℤ) : 3 ∣ targetNumerator q := by
  rw [Int.dvd_iff_emod_eq_zero, ← (numerator_congr (Int.mod_modEq q 3)).eq]
  have h : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> decide

theorem dividedTarget_exact (q : ℤ) : 3 * dividedTarget q = targetNumerator q :=
  Int.mul_ediv_cancel' (targetNumerator_dvd q)

theorem dividedTarget_congr {q r : ℤ} (h : q ≡ r [ZMOD 9]) :
    dividedTarget q ≡ dividedTarget r [ZMOD 3] := by
  apply Int.ModEq.mul_left_cancel' (show (3 : ℤ) ≠ 0 by decide)
  rw [dividedTarget_exact, dividedTarget_exact]
  exact numerator_congr h

/-- Every integral unit at three reduces to one of the six cases. -/
theorem unit_mod_nine (q : ℤ) (hq : ¬3 ∣ q) : q % 9 ∈ [1, 2, 4, 5, 7, 8] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem dividedTarget_units :
    [1, 2, 4, 5, 7, 8].map (fun q => dividedTarget q % 3) = [0, 2, 2, 1, 1, 0] := by
  decide

/-- The normalized pressure coefficients `n*f_n/12` used through degree 24. -/
def pressure : ℕ → ℤ
  | 4 => 1
  | 6 => 11
  | 8 => 125
  | 10 => 1650
  | 12 => 24044
  | 14 => 372365
  | 16 => 6019677
  | 18 => 100505204
  | 20 => 1720761211
  | 22 => 30061241375
  | 24 => 533917594764
  | _ => 0

theorem pressure_residues :
    [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24].map (fun n => pressure n % 3) =
      [1, 2, 2, 0, 2, 2, 0, 2, 1, 2, 0] := by decide

/-- Targets before homogenization. The divided row replaces the ordinary row 18. -/
def target (q : ℤ) (n : ℕ) : ZMod 3 :=
  if n = 18 then (dividedTarget q : ZMod 3) else (q * pressure n : ℤ)

theorem target_congr {q r : ℤ} (h : q ≡ r [ZMOD 9]) (n : ℕ) :
    target q n = target r n := by
  unfold target
  split
  · exact (ZMod.intCast_eq_intCast_iff _ _ 3).mpr (dividedTarget_congr h)
  · apply (ZMod.intCast_eq_intCast_iff _ _ 3).mpr
    exact (Int.ModEq.of_dvd (show (3 : ℤ) ∣ 9 by decide) h).mul_right _

@[simp] theorem zero_target (n : ℕ) : target 0 n = 0 := by
  simp [target, show dividedTarget 0 = 0 by decide]

section Reduction

open MvPolynomial

/-- The sixth variable is reused for the homogenizer Z after eliminating d. -/
inductive Var | a | b | x | y | c | d
open Var

abbrev Poly := MvPolynomial Var (ZMod 3)

noncomputable section

def remainder₆ : Poly := X x ^ 2 - X y ^ 2 - X c * (X x + X y)

/-- The input polynomials are already cube rooted at multiples of three.
Insert the explicit order-six row independently of the input. -/
def row (R : ℕ → Poly) (n : ℕ) : Poly :=
  if n = 6 then X d + remainder₆ else R n

def substitute (q : ℤ) : Var → Poly
  | d => C (target q 6) * X d - remainder₆
  | i => X i

def rootExponent (n : ℕ) := if 3 ∣ n then 3 else 1

def generator (R : ℕ → Poly) (q : ℤ) (n : ℕ) : Poly :=
  eval₂Hom C (substitute q) (row R n) -
    C (target q n) * X d ^ (n / rootExponent n / 2)

/-- Use `skip = 0` for the six units, 4 for a pole and 18 for positive valuation
at unit scale. -/
def active (skip n : ℕ) := 4 ≤ n ∧ n ≤ 24 ∧ 2 ∣ n ∧ n ≠ skip

def rowIdeal (R : ℕ → Poly) (q : ℤ) (skip : ℕ) : Ideal Poly :=
  Ideal.span {g | ∃ n, active skip n ∧ n ≠ 6 ∧ g = generator R q n}

/-- Exactly the six memberships needed on each of the two zero-target branches. -/
structure ZeroCertificates (I : Ideal Poly) : Prop where
  at_x : X x ^ 15 ∈ I ⊔ Ideal.span {X c}
  at_y : X y ^ 15 ∈ I ⊔ Ideal.span {X c}
  at_a_sub_c : X c ^ 11 * (X a - X c) ^ 11 ∈ I
  at_b_add_c : X c ^ 11 * (X b + X c) ^ 11 ∈ I
  at_x_sub_c : X c ^ 11 * (X x - X c) ^ 11 ∈ I
  at_y_add_c : X c ^ 11 * (X y + X c) ^ 11 ∈ I

/-- The external finite calculations in `cyclic.py`, expressed as ideal memberships. -/
structure Certificates (R : ℕ → Poly) : Prop where
  unit : ∀ q ∈ ([1, 2, 4, 5, 7, 8] : List ℤ), X d ^ 12 ∈ rowIdeal R q 0
  pole : ZeroCertificates (rowIdeal R 0 4)
  positive : ZeroCertificates (rowIdeal R 0 18)

variable {K : Type*} [Field K] [CharP K 3]

def embed (K : Type*) [Field K] [CharP K 3] : ZMod 3 →+* K :=
  ZMod.castHom (dvd_refl 3) K

def atPoint (p : Var → K) : Poly →+* K := eval₂Hom (embed K) p

@[simp] theorem atPoint_X (p : Var → K) (i : Var) : atPoint p (X i) = p i :=
  eval₂Hom_X' _ _ _

@[simp] theorem atPoint_C (p : Var → K) (r : ZMod 3) : atPoint p (C r) = embed K r :=
  eval₂Hom_C _ _ _

/-- In the diagonal coordinates `x ± i*y`, the order-six row agrees with the
quadratic used to eliminate `d`, including in extension fields. -/
theorem row_six_formula (p : Var → K) (R : ℕ → Poly)
    (i : K) (hi : i ^ 2 = -1) :
    atPoint p (row R 6) =
      p d - (p x + i * p y)^2 - (p x - i * p y)^2 +
        (1-i) * p c * (p x + i * p y + i * (p x - i * p y)) := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [row, ite_eq_left rfl]
  simp only [remainder₆, map_sub, map_add, map_pow, map_mul, atPoint_X]
  rw [add_sq, sub_sq, mul_pow, hi]
  have h : i * (p x - i * p y) = i * p x + p y := by
    rw [mul_sub, ← mul_assoc i i, ← pow_two, hi, neg_one_mul, sub_neg_eq_add]
  rw [h]
  have h' : (1-i) * p c * (p x + i * p y + (i * p x + p y)) =
      (1 - i^2) * p c * (p x + p y) := by ring
  rw [h', hi]
  apply sub_eq_zero.mp
  calc
    _ = 3 * (p x ^ 2 - p y ^ 2 - p c * (p x + p y)) := by ring
    _ = 0 := by rw [h3, zero_mul]

def normalized (p : Var → K) : Var → K
  | d => 1
  | i => p i

/-- Before removing the powers, so uniqueness of the cube roots is part of the proof. -/
def Matches (R : ℕ → Poly) (p : Var → K) (q : ℤ) (skip : ℕ) : Prop :=
  ∀ n, active skip n →
    (atPoint p (row R n)) ^ rootExponent n = embed K (target q n)

theorem cube_eq {s : K} {r : ZMod 3} (h : s ^ 3 = embed K r) : s = embed K r := by
  have hF : ∀ z : ZMod 3, z ^ 3 = z := by decide
  apply sub_eq_zero.mp
  apply (pow_eq_zero_iff (show 3 ≠ 0 by decide)).mp
  rw [sub_pow_char, h, ← map_pow, hF, sub_self]

variable {R : ℕ → Poly} {p : Var → K} {q : ℤ} {skip : ℕ}

theorem Matches.root (h : Matches R p q skip) {n : ℕ} (hn : active skip n) :
    atPoint p (row R n) = embed K (target q n) := by
  have he := h n hn
  unfold rootExponent at he
  split at he
  · exact cube_eq he
  · simpa using he

theorem Matches.six (h : Matches R p q skip) (hs : skip ≠ 6) :
    p d + (p x ^ 2 - p y ^ 2 - p c * (p x + p y)) = embed K (target q 6) := by
  simpa [row, remainder₆] using h.root (n := 6) ⟨by decide, by decide, by decide, Ne.symm hs⟩

theorem Matches.eliminate (h : Matches R p q skip) (hs : skip ≠ 6) (F : Poly) :
    atPoint (normalized p) (eval₂Hom C (substitute q) F) = atPoint p F := by
  rw [map_eval₂Hom]
  apply eval₂Hom_congr _ _ rfl
  · exact RingHom.ext fun _ => atPoint_C _ _
  · funext i
    cases i <;> simp [substitute, normalized, remainder₆]
    rw [← h.six hs, add_sub_cancel_right]

theorem Matches.ideal (h : Matches R p q skip) (hs : skip ≠ 6) :
    rowIdeal R q skip ≤ RingHom.ker (atPoint (normalized p)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨n, hn, _, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rw [generator, map_sub, h.eliminate hs, h.root hn]
  simp [normalized]

theorem unit_impossible (cert : Certificates R) (hq : ¬3 ∣ q) (h : Matches R p q 0) : False := by
  have h' : Matches R p (q % 9) 0 := by
    intro n hn
    rw [target_congr (Int.mod_modEq q 9)]
    exact h n hn
  have hz := RingHom.mem_ker.mp (h'.ideal (by decide) (cert.unit _ (unit_mod_nine q hq)))
  simp [normalized] at hz

def Straight (p : Var → K) : Prop := p c = 0 ∧ p x = 0 ∧ p y = 0 ∧ p d = 0

/-- The exceptional point up to multiplication by the nonzero residue `p c`. -/
def Exceptional {K : Type*} [CommRing K] (p : Var → K) : Prop :=
  p c ≠ 0 ∧ p a = p c ∧ p b = -p c ∧ p x = p c ∧ p y = -p c ∧ p d = 0

theorem residue_split (cert : ZeroCertificates (rowIdeal R 0 skip)) (hs : skip ≠ 6)
    (h : Matches R p 0 skip) : Straight p ∨ Exceptional p := by
  have hi := h.ideal hs
  have hd := h.six hs
  by_cases hc : p c = 0
  · left
    have hi' : rowIdeal R 0 skip ⊔ Ideal.span {X c} ≤ RingHom.ker (atPoint (normalized p)) :=
      sup_le hi <| Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <|
        RingHom.mem_ker.mpr (by simp [normalized, hc])
    have hx := RingHom.mem_ker.mp (hi' cert.at_x)
    have hy := RingHom.mem_ker.mp (hi' cert.at_y)
    simp [normalized] at hx hy
    exact ⟨hc, hx, hy, by simpa [hc, hx, hy] using hd⟩
  · right
    have ha := RingHom.mem_ker.mp (hi cert.at_a_sub_c)
    have hb := RingHom.mem_ker.mp (hi cert.at_b_add_c)
    have hx := RingHom.mem_ker.mp (hi cert.at_x_sub_c)
    have hy := RingHom.mem_ker.mp (hi cert.at_y_add_c)
    simp [normalized, hc, sub_eq_zero, add_eq_zero_iff_eq_neg] at ha hb hx hy
    refine ⟨hc, ha, hb, hx, hy, ?_⟩
    simpa [hx, hy] using hd

/-- The three cases left by the scale and the valuation of the multiplier. -/
def FiniteMatch (R : ℕ → Poly) (p : Var → K) : Prop :=
  (∃ q, ¬3 ∣ q ∧ Matches R p q 0) ∨ Matches R p 0 4 ∨ Matches R p 0 18

theorem finite_split (cert : Certificates R) (h : FiniteMatch R p) :
    Straight p ∨ Exceptional p := by
  rcases h with ⟨q, hq, h⟩ | h | h
  · exact (unit_impossible cert hq h).elim
  · exact residue_split cert.pole (by decide) h
  · exact residue_split cert.positive (by decide) h

end
end Reduction

/-- Number of returning cubic lattice walks of length `4*j` from the binomial formula. -/
def walks (j : ℕ) : ℕ :=
  Nat.choose (4*j) (2*j) *
    ∑ r ∈ Finset.range (2*j + 1), Nat.choose (2*j) r ^ 2 * Nat.choose (2*r) r

/-- Coefficient of the logarithmic derivative `t N'/N` in degree `4*j`. -/
def logDerivative (j : ℕ) : ℤ := -2 * (-4)^j * walks j

/-- Candidate integral coefficients through degree 36, including the constant. -/
def normTable : ℕ → ℤ
  | 0 => 1
  | 4 => 180
  | 8 => -162720
  | 12 => 315392064
  | 16 => -813107427840
  | 20 => 2447649732704256
  | 24 => -8127545173824233472
  | 28 => 28883594215230626119680
  | 32 => -107890492226760041890185216
  | 36 => 418684481696270661693508419584
  | _ => 0

/-- Coefficient equations from multiplying the logarithmic derivative by `N`.
The sum uses the vanishing away from multiples of four. -/
def NormRecurrence (N : ℕ → ℤ) : Prop :=
  N 0 = 1 ∧ ∀ n, 0 < n → n ≤ 36 →
    n * N n = ∑ j ∈ Finset.range (n / 4), logDerivative (j+1) * N (n - 4*(j+1))

theorem normTable_correct : NormRecurrence normTable := by
  have h : ∀ i : Fin 37,
      i.val * normTable i.val = ∑ j ∈ Finset.range (i.val / 4),
        logDerivative (j+1) * normTable (i.val - 4*(j+1)) := by
    unfold logDerivative walks
    rw [Nat.choose_eq_fast_choose]
    decide +kernel
  exact ⟨rfl, fun n _ hn => h ⟨n, by omega⟩⟩

theorem norm_exact {N : ℕ → ℤ} (h : NormRecurrence N) (n : ℕ) (hn : n ≤ 36) :
    N n = normTable n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact h.1
    have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
    rw [h.2 n hpos hn, normTable_correct.2 n hpos hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih (n - 4*(j+1)) (by omega) (by omega)]

theorem norm_mod_three {N : ℕ → ℤ} (h : NormRecurrence N) (n : ℕ) (hn : n ≤ 36) :
    N n % 3 = if n = 0 then 1 else if n = 36 then 2 else 0 := by
  rw [norm_exact h n hn]
  have hd : ∀ i : Fin 37, normTable i.val % 3 =
      if i.val = 0 then 1 else if i.val = 36 then 2 else 0 := by decide
  exact hd ⟨n, by omega⟩

section ExceptionalNorm

open PowerSeries

variable {K : Type*} [Field K] [CharP K 3] {N : PowerSeries K} {s : K}

/-- Reduction of the integer norm table after substituting `s*t` for `t`.
Only coefficients through degree 36 are used. -/
def NormReduction (N : PowerSeries K) (s : K) : Prop :=
  ∃ A : ℕ → ℤ, NormRecurrence A ∧ ∀ n ≤ 36, coeff n N = s ^ n * (A n : K)

theorem norm_reduction_coeff (h : NormReduction N s) (n : ℕ) (hn : n ≤ 36) :
    coeff n N = s ^ n * (if n = 0 then 1 else if n = 36 then 2 else 0) := by
  obtain ⟨A, hA, ha⟩ := h
  have hc : (A n : K) = ((A n % 3 : ℤ) : K) :=
    (CharP.intCast_eq_intCast K 3).mpr (Int.mod_modEq (A n) 3).symm
  rw [ha n hn, hc, norm_mod_three hA n hn]
  split_ifs <;> simp

theorem norm_order (hs : s ≠ 0) (h : NormReduction N s) : (N - 1).order = 36 := by
  have h2 : (2 : K) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide)
  change (N - 1).order = (↑(36 : ℕ) : ℕ∞)
  apply order_eq_nat.mpr
  constructor
  · rw [map_sub, norm_reduction_coeff h 36 le_rfl]
    simp [hs, h2]
  · intro n hn
    rw [map_sub, norm_reduction_coeff h n hn.le]
    by_cases hzero : n = 0
    · simp [hzero]
    · simp [hzero, hn.ne]

end ExceptionalNorm

/-- For each sign first choose positions on axes 1 and 2, then the subset
on axis 1. Matching the two counts gives the two squares. -/
theorem walks_eq (j : ℕ) :
    walks j = Nat.choose (4*j) (2*j) * ∑ r ∈ Finset.range (2*j+1),
      ∑ k ∈ Finset.range (r+1), (Nat.choose (2*j) r * Nat.choose r k) ^ 2 := by
  simp only [walks, mul_pow, ← Finset.mul_sum, Nat.sum_range_choose_sq]

/-- All coefficients of the exceptional Euler derivative, including degree zero. -/
def ghost (n : ℕ) : ℤ :=
  if 0 < n ∧ 4 ∣ n then logDerivative (n / 4) else 0

section
open PowerSeries

/-- Extract the exact integer recurrence from the series equation for the Euler
derivative. Reindexing the antidiagonal by the nonzero multiples of four
works in every degree. -/
theorem norm_recurrence_of_ghost {A : PowerSeries ℤ} (hA : constantCoeff A = 1)
    (hd : X * derivative A = mk ghost * A) : NormRecurrence (fun n => coeff n A) := by
  refine ⟨by simpa using hA, ?_⟩
  intro n hn _
  have he : (n : ℤ) * coeff n A = coeff n (X * derivative A) := by
    cases n with
    | zero => omega
    | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  rw [he, hd, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, ghost, ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => 4 * (j+1)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at *
    omega
  · intro j _ k _ heq
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨i/4 - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

theorem norm_reduction_of_ghost {A : PowerSeries ℤ} (hA : constantCoeff A = 1)
    (hd : X * derivative A = mk ghost * A) {K : Type*} [Field K] (s : K) :
    NormReduction (rescale s (map (Int.castRingHom K) A)) s := by
  refine ⟨_, norm_recurrence_of_ghost hA hd, fun n _ => ?_⟩
  rw [coeff_rescale, coeff_map, Int.coe_castRingHom]

end

section

open Matrix

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]

/-- A single state with the same transition weight in each column. -/
def constantTransition (w : ι → S) (r : S) : Matrix ι ι S :=
  Matrix.of fun i _ => r * w i

theorem det_constantTransition (w : ι → S) (r : S) :
    (1 - constantTransition w r).det = 1 - r * ∑ j, w j := by
  let u : Matrix ι Unit S := Matrix.of fun i _ => w i
  let v : Matrix Unit ι S := Matrix.of fun _ _ => r
  have he : constantTransition w r = u * v := by
    ext i j
    simp [u, v, constantTransition, Matrix.mul_apply, mul_comm]
  rw [he, det_one_sub_mul_comm, det_unique]
  simp [v, u, Matrix.mul_apply, Finset.mul_sum]

/-- The determinant at the exceptional point with both off-diagonals set to
zero. The parameter `s` incorporates the common scale and the length variable. -/
theorem det_exceptional (w : ι → S) (s i : S) :
    (fromBlocks (1 - constantTransition w ((1-i)*s)) (0 : Matrix ι ι S)
        0 (1 - constantTransition w ((1+i)*s))).det =
    (1 - (1-i)*s * ∑ j, w j) * (1 - (1+i)*s * ∑ j, w j) := by
  rw [det_fromBlocks_zero₂₁, det_constantTransition, det_constantTransition]

/-- Even walk counts with matched steps along each axis, zero in odd degrees. -/
def closedWalks (n : ℕ) : ℕ :=
  if 2 ∣ n then Nat.choose n (n/2) * ∑ r ∈ Finset.range (n/2+1),
    ∑ k ∈ Finset.range (r+1), (Nat.choose (n/2) r * Nat.choose r k) ^ 2 else 0

theorem closedWalks_four (j : ℕ) : closedWalks (4*j) = walks j := by
  rw [closedWalks, ite_eq_left (by omega), show 4*j/2 = 2*j by omega, walks_eq]

/-- The two fourth powers agree and their squares cancel. -/
theorem ghost_eq (i : S) (hi : i ^ 2 = -1) (n : ℕ) (hn : 0 < n) :
    (ghost n : S) = -((1-i)^n + (1+i)^n) * (closedWalks n : S) := by
  have he : (1-i)^2 = -2*i := by rw [sub_sq, hi]; ring
  have ho : (1+i)^2 = 2*i := by rw [add_sq, hi]; ring
  have hf : (1-i)^4 = -4 := by
    rw [show 4 = 2*2 by rfl, pow_mul, he, mul_pow, hi]; ring
  have hg : (1+i)^4 = -4 := by
    rw [show 4 = 2*2 by rfl, pow_mul, ho, mul_pow, hi]; ring
  by_cases h : 4 ∣ n
  · obtain ⟨j, rfl⟩ := h
    rw [ghost, ite_eq_left ⟨hn, by omega⟩, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
      closedWalks_four, pow_mul, pow_mul, hf, hg, logDerivative]
    push_cast
    ring
  rw [ghost, ite_eq_right (by simp [h]), Int.cast_zero]
  by_cases h2 : 2 ∣ n
  · obtain ⟨j, hj⟩ : ∃ j, n = 4*j+2 := ⟨n/4, by omega⟩
    rw [hj, pow_add, pow_add, pow_mul, pow_mul, hf, hg, he, ho]
    ring
  · simp [closedWalks, h2]

end

section MatrixReductions

open Matrix Var

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- One diagonal label, including the ray weight `w u` of the outgoing step.
For the other state replace `i` by `-i`. -/
def diagonalState (p : Var → K) (w : ι → K) (opp : ι → ι) (t i : K) :
    Matrix ι ι K :=
  Matrix.of fun u v =>
    (if u = v then p a + i * p b
     else if opp u = v then (1-i) * p c
     else p x + i * p y) * t * w u

omit [Fintype ι] in
theorem Exceptional.constant {p : Var → K} (h : Exceptional p) (w : ι → K)
    (opp : ι → ι) (t i : K) :
    diagonalState p w opp t i = constantTransition w ((1-i) * (p c * t)) := by
  obtain ⟨_, ha, hb, hx, hy, _⟩ := h
  ext u v
  simp only [diagonalState, constantTransition, of_apply, ha, hb, hx, hy]
  split_ifs <;> ring

/-- Specialize the two diagonal labels and obtain the two factors using
the common unit scale `p c`. -/
theorem Exceptional.det {p : Var → K} (h : Exceptional p) (w : ι → K)
    (opp : ι → ι) (t i : K) :
    (fromBlocks (1 - diagonalState p w opp t i) (0 : Matrix ι ι K)
        0 (1 - diagonalState p w opp t (-i))).det =
    (1 - (1-i)*(p c * t) * ∑ j, w j) * (1 - (1+i)*(p c * t) * ∑ j, w j) := by
  rw [h.constant, h.constant, sub_neg_eq_add, det_exceptional]

end MatrixReductions

section CubicWalks

open AddMonoidAlgebra Finset

variable {S : Type*} [CommRing S]

/-- Three single steps with the same sign `s`. -/
noncomputable def steps (S : Type*) [CommRing S] (s : ℤ) :
    AddMonoidAlgebra S (Fin 3 → ℤ) :=
  single ![s, 0, 0] 1 + single ![0, s, 0] 1 + single ![0, 0, s] 1

private def endpoint (s : ℤ) (m r k : ℕ) : Fin 3 → ℤ :=
  k • ![s, 0, 0] + (r - k) • ![0, s, 0] + (m - r) • ![0, 0, s]

private theorem endpoint_cancel {m r k n t l : ℕ}
    (hr : r ≤ m) (hk : k ≤ r) (ht : t ≤ n) (hl : l ≤ t) :
    endpoint 1 m r k + endpoint (-1) n t l = 0 ↔ m = n ∧ r = t ∧ k = l := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    simp [endpoint] at h₀ h₁ h₂
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    funext i
    fin_cases i <;> simp [endpoint]

private theorem steps_pow (s : ℤ) (m : ℕ) :
    steps S s ^ m = ∑ r ∈ range (m+1), ∑ k ∈ range (r+1),
      single (endpoint s m r k) ((m.choose r : S) * r.choose k) := by
  rw [steps, add_pow]
  refine sum_congr rfl fun r _ => ?_
  rw [add_pow, sum_mul, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [single_pow, natCast_def, single_mul_single, one_pow, one_mul, mul_one, add_zero,
    endpoint]
  rw [mul_comm]

private theorem steps_pair (m n d : ℕ) :
    (steps S 1 ^ m * steps S (-1) ^ n * d).coeff 0 =
    if m = n then (d : S) * ∑ r ∈ range (m+1), ∑ k ∈ range (r+1),
      ((m.choose r : S) * r.choose k) ^ 2 else 0 := by
  simp only [steps_pow, sum_mul]
  simp only [mul_sum, sum_mul, natCast_def, single_mul_single, add_zero,
    coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
  by_cases h : m = n
  · subst n
    rw [ite_eq_left rfl]
    refine sum_congr rfl fun r hr => sum_congr rfl fun k hk => ?_
    have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [sum_eq_single_of_mem r hr, sum_eq_single_of_mem k hk]
    · rw [ite_eq_left ((endpoint_cancel hr' hk' hr' hk').mpr ⟨rfl, rfl, rfl⟩)]
      ring
    · intro l hl hlk
      rw [ite_eq_right]
      exact fun he => hlk ((endpoint_cancel hr' hk' hr'
        (Nat.le_of_lt_succ (mem_range.mp hl))).mp he).2.2.symm
    · intro t ht htr
      refine sum_eq_zero fun l hl => ite_eq_right ?_
      exact fun he => htr ((endpoint_cancel hr' hk'
        (Nat.le_of_lt_succ (mem_range.mp ht)) (Nat.le_of_lt_succ (mem_range.mp hl))).mp he).2.1.symm
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r hr => sum_eq_zero fun k hk =>
      sum_eq_zero fun t ht => sum_eq_zero fun l hl => ite_eq_right ?_
    exact fun he => h ((endpoint_cancel (Nat.le_of_lt_succ (mem_range.mp hr))
      (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp ht))
      (Nat.le_of_lt_succ (mem_range.mp hl))).mp he).1

/-- The exact Laurent constant term of a power of the sum of the six rays. -/
theorem cubic_walks (S : Type*) [CommRing S] (n : ℕ) :
    ((steps S 1 + steps S (-1)) ^ n).coeff 0 = (closedWalks n : S) := by
  rw [add_pow, coeff_sum, Finsupp.finsetSum_apply]
  simp only [steps_pair]
  rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega))]
  · rw [closedWalks]
    split_ifs <;> first | push_cast; rfl | omega
  · intro m hm hne
    rw [ite_eq_right]
    have hm' := mem_range.mp hm
    omega

end CubicWalks

section NormIdentity

open PowerSeries

variable {S : Type*} [CommRing S]

noncomputable def linearGhost (x : S) : PowerSeries S :=
  mk fun n => if n = 0 then 0 else -(x^n)

theorem linear_ghost_eq (x : S) :
    X * derivative (1 - C x * X) = linearGhost x * (1 - C x * X) := by
  rw [map_sub, derivative_one, derivative_C_mul_X, zero_sub, mul_sub, mul_one, ← mul_assoc]
  ext n
  cases n with
  | zero => simp [linearGhost]
  | succ n =>
    rw [coeff_succ_X_mul, map_sub, coeff_succ_mul_X, coeff_mul_C, map_neg]
    cases n with
    | zero => simp [linearGhost]
    | succ n => simp [linearGhost, pow_succ]

abbrev Phase (S : Type*) [CommRing S] := AddMonoidAlgebra S (Fin 3 → ℤ)

noncomputable def weightedSteps (x : S) : Phase S :=
  AddMonoidAlgebra.single 0 x * (steps S 1 + steps S (-1))

/-- The normalized rank-one factors, over the Laurent ring of the three phases. -/
noncomputable def exceptionalLift (i : S) : PowerSeries (Phase S) :=
  (1 - C (weightedSteps (1-i)) * X) * (1 - C (weightedSteps (1+i)) * X)

noncomputable def liftGhost (i : S) : PowerSeries (Phase S) :=
  linearGhost (weightedSteps (1-i)) + linearGhost (weightedSteps (1+i))

theorem exceptionalLift_derivative (i : S) :
    X * derivative (exceptionalLift i) = liftGhost i * exceptionalLift i := by
  rw [exceptionalLift, Derivation.leibniz, smul_eq_mul, smul_eq_mul, liftGhost]
  generalize weightedSteps (1-i) = u
  generalize weightedSteps (1+i) = v
  rw [mul_add, ← mul_assoc, mul_comm X, mul_assoc _ X, linear_ghost_eq v]
  rw [← mul_assoc X, mul_comm X, mul_assoc _ X, linear_ghost_eq u]
  ring

theorem liftGhost_constant_term (i : S) (hi : i^2 = -1) (n : ℕ) :
    (coeff n (liftGhost i)).coeff 0 = (ghost n : S) := by
  by_cases h : n = 0
  · simp [h, liftGhost, linearGhost, ghost]
  rw [ghost_eq i hi n (Nat.pos_of_ne_zero h)]
  simp only [liftGhost, map_add, linearGhost, coeff_mk, ite_eq_right h,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, Finsupp.add_apply, Finsupp.neg_apply,
    weightedSteps, mul_pow, AddMonoidAlgebra.single_pow, smul_zero,
    AddMonoidAlgebra.coeff_single_zero_mul, cubic_walks]
  ring

/-- Characteristic-zero identity defining the multiplicative constant term
when its coefficients are integral. -/
def IsNorm (P : PowerSeries (Phase S)) (A : PowerSeries ℤ) : Prop :=
  constantCoeff A = 1 ∧ ∀ G, X * derivative P = G * P →
    map (Int.castRingHom S) (X * derivative A) =
      mk (fun n => (coeff n G).coeff 0) * map (Int.castRingHom S) A

theorem exceptional_norm_derivative [CharZero S] {i : S} (hi : i^2 = -1)
    {A : PowerSeries ℤ} (h : IsNorm (exceptionalLift i) A) :
    X * derivative A = mk ghost * A := by
  apply map_injective (Int.castRingHom S) Int.cast_injective
  rw [h.2 _ (exceptionalLift_derivative i), map_mul]
  congr 1
  ext n
  rw [coeff_mk, liftGhost_constant_term i hi, coeff_map, coeff_mk, Int.coe_castRingHom]

theorem exceptional_norm_order [CharZero S] {i : S} (hi : i^2 = -1)
    {A : PowerSeries ℤ} (h : IsNorm (exceptionalLift i) A)
    {K : Type*} [Field K] [CharP K 3] {s : K} (hs : s ≠ 0) :
    (rescale s (map (Int.castRingHom K) A) - 1).order = 36 :=
  norm_order hs (norm_reduction_of_ghost h.1 (exceptional_norm_derivative hi h) s)

end NormIdentity

section RayPhases

open PowerSeries Var

variable {S : Type*} [CommRing S]

noncomputable def scalarLift (S : Type*) [CommRing S] :
    S →+* PowerSeries (Phase S) := C.comp AddMonoidAlgebra.singleZeroRingHom

/-- Assign the six signed rays their six Laurent monomials. -/
noncomputable def rayPhases (S : Type*) [CommRing S] (u : Fin 3 × Bool) :
    PowerSeries (Phase S) :=
  let s : ℤ := if u.2 then 1 else -1
  C (AddMonoidAlgebra.single (![![s, 0, 0], ![0, s, 0], ![0, 0, s]] u.1) 1)

theorem rayPhases_sum (S : Type*) [CommRing S] :
    ∑ u, rayPhases S u = C (steps S 1 + steps S (-1)) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, rayPhases, steps]
  abel

private theorem weightedSteps_lift (x : S) :
    C (weightedSteps x) = scalarLift S x * C (steps S 1 + steps S (-1)) := by
  rw [weightedSteps, map_mul]
  rfl

private theorem rescale_C_eq (a b : S) : rescale a (C b) = C b := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with hn <;> simp [*]

/-- The six-ray determinant in the actual Laurent series ring is the
rescaled exceptional lift. -/
theorem Exceptional.laurent_det {K : Type*} [Field K] {p : Var → K} (h : Exceptional p)
    (opp : Fin 3 × Bool → Fin 3 × Bool) (i : K) :
    let D := diagonalState (scalarLift K ∘ p) (rayPhases K) opp X
    (Matrix.fromBlocks (1 - D (scalarLift K i))
      (0 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) (PowerSeries (Phase K)))
      0 (1 - D (-scalarLift K i))).det =
        rescale (AddMonoidAlgebra.single 0 (p c)) (exceptionalLift i) := by
  have he : Exceptional (scalarLift K ∘ p) := by
    obtain ⟨hc, ha, hb, hx, hy, hd⟩ := h
    simp [Exceptional, hc, ha, hb, hx, hy, hd]
  dsimp only
  rw [he.det, rayPhases_sum, exceptionalLift]
  simp only [map_mul, map_sub, map_one, rescale_X, rescale_C_eq, Function.comp_apply]
  rw [weightedSteps_lift, weightedSteps_lift, map_sub (scalarLift K),
    map_add (scalarLift K), map_one]
  change _ = (1 - _ * (scalarLift K (p c) * X)) * (1 - _ * (scalarLift K (p c) * X))
  ring

end RayPhases

section Conclusion

open PowerSeries Var

variable {K : Type*} [Field K] [CharP K 3] {p : Var → K} {R : ℕ → Poly}

/-- If the reduced norm has any order other than 36 after subtracting one,
only the straight residue is possible. -/
theorem straight_of_norm (cert : Certificates R) (h : FiniteMatch R p) {N : PowerSeries K}
    (he : Exceptional p → NormReduction N (p c)) (hn : (N - 1).order ≠ 36) :
    Straight p := by
  rcases finite_split cert h with hs | hx
  · exact hs
  · exact (hn (norm_order hx.1 (he hx))).elim

/-- At a pole the decay argument gives reduced norm one. -/
theorem pole_straight (cert : Certificates R) (h : Matches R p 0 4)
    (he : Exceptional p → NormReduction (1 : PowerSeries K) (p c)) :
    Straight p :=
  straight_of_norm cert (Or.inr (Or.inl h)) he (by simp)

end Conclusion

end Turns.Residue
