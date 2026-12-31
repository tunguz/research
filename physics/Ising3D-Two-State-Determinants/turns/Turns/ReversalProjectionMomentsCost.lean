import Turns.ReversalProjectionMomentsTensor
import Turns.AxisLog

/-!
# Total negative phase degree in the projected logarithm

The outer variable records Y-degree, with a₀ independent until regrouping.
The inner variable records total degree in p, E and q. The remaining
parameters lie in the coefficient ring.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments

open PowerSeries Finset
variable {R : Type*} [CommRing R]
variable {m n : ℕ}

theorem bounded_zero : Bounded (0 : Phases R) n := by
  simp [Bounded]

theorem Bounded.neg {F : Phases R} (hf : Bounded F n) : Bounded (-F) n := by
  intro e he
  apply hf
  simpa using he

theorem bounded_sum {ι : Type*} {s : Finset ι} {f : ι → Phases R}
    (h : ∀ i ∈ s, Bounded (f i) n) : Bounded (∑ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bounded_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

abbrev First (R : Type*) [CommRing R] := PowerSeries (Phases R)
abbrev Double (R : Type*) [CommRing R] := PowerSeries (First R)

def Low (P : First R) : Prop := ∀ n, Bounded (coeff n P) n
def Good (P : Double R) : Prop := ∀ j, Low (coeff j P)

theorem low_zero : Low (0 : First R) := by
  intro n
  rw [map_zero]
  exact bounded_zero

theorem Low.add {F G : First R} (hf : Low F) (hg : Low G) : Low (F+G) := by
  intro n
  rw [map_add]
  exact (hf n).add (hg n)

theorem Low.neg {F : First R} (hf : Low F) : Low (-F) := by
  intro n
  rw [map_neg]
  exact (hf n).neg

theorem Low.mul {F G : First R} (hf : Low F) (hg : Low G) : Low (F*G) := by
  intro n
  rw [coeff_mul]
  refine bounded_sum (fun i hi => ?_)
  exact ((hf i.1).mul (hg i.2)).mono (mem_antidiagonal.mp hi).le

theorem low_sum {ι : Type*} {s : Finset ι} {f : ι → First R}
    (h : ∀ i ∈ s, Low (f i)) : Low (∑ i ∈ s, f i) := by
  intro n
  rw [map_sum]
  exact bounded_sum (fun i hi => h i hi n)

theorem low_C {F : Phases R} (hf : Bounded F 0) : Low (C F) := by
  intro n
  rw [coeff_C]
  split
  · exact hf.mono (Nat.zero_le _)
  · exact bounded_zero

theorem low_once {F : Phases R} (hf : Bounded F 1) : Low (C F * X) := by
  intro n
  rw [coeff_C_mul, coeff_X]
  split
  · subst n
    simpa using hf
  · rw [mul_zero]
    exact bounded_zero

theorem low_one : Low (1 : First R) := by
  simpa using low_C (bounded_one (R := R))

theorem good_C {F : First R} (hf : Low F) : Good (C F) := by
  intro n
  rw [coeff_C]
  split
  · exact hf
  · exact low_zero

theorem good_one : Good (1 : Double R) := by
  simpa using good_C (low_one (R := R))

theorem good_X : Good (X : Double R) := by
  intro n
  rw [coeff_X]
  split
  · exact low_one
  · exact low_zero

section GoodLemmas
variable {F G : Double R}

theorem Good.add (hf : Good F) (hg : Good G) : Good (F+G) := by
  intro n
  rw [map_add]
  exact (hf n).add (hg n)

theorem Good.sub (hf : Good F) (hg : Good G) : Good (F-G) := by
  intro n
  rw [map_sub, sub_eq_add_neg]
  exact (hf n).add (hg n).neg

theorem Good.mul (hf : Good F) (hg : Good G) : Good (F*G) := by
  intro n
  rw [coeff_mul]
  exact low_sum (fun i _ => (hf i.1).mul (hg i.2))

theorem Good.pow (hf : Good F) (j : ℕ) : Good (F^j) := by
  induction j with
  | zero => rw [pow_zero]; exact good_one
  | succ j ih => rw [pow_succ]; exact ih.mul hf

theorem low_rational [Algebra ℚ R] (q : ℚ) : Low (algebraMap ℚ (First R) q) := by
  rw [show algebraMap ℚ (First R) q = C (AddMonoidAlgebra.single 0 (algebraMap ℚ R q)) by
    rw [PowerSeries.algebraMap_apply]
    rfl]
  exact low_C (bounded_single _ _ (by decide))

theorem Good.log [Algebra ℚ R] (hf : Good F) (h₀ : constantCoeff F = 1) : Good (logOf F) := by
  intro j
  have h := Axis.coeff_log_complement (1-F) (by simp [h₀]) j
  rw [sub_sub_cancel] at h
  rw [h]
  exact low_sum (fun i _ => (low_rational _).mul (((good_one.sub hf).pow i) j))

end GoodLemmas

/-- Constants in the Laurent phases, and the phase variables with their inverses. -/
def const (x : R) : Phases R := AddMonoidAlgebra.single 0 x
def axis : Fin 3 → Exponents := ![(1,0,0),(0,1,0),(0,0,1)]
def V (i : Fin 3) : Phases R := AddMonoidAlgebra.single (axis i) 1
def W (i : Fin 3) : Phases R := AddMonoidAlgebra.single (-axis i) 1

theorem vc (i : Fin 3) : Bounded (V (R := R) i) 0 := by
  apply bounded_single
  fin_cases i <;> decide

theorem wc (i : Fin 3) : Bounded (W (R := R) i) 1 := by
  apply bounded_single
  fin_cases i <;> decide

theorem cc (x : R) : Bounded (const x) 0 :=
  bounded_single _ _ (by decide)

theorem VW (i : Fin 3) : (V i : Phases R) * W i = 1 := by
  rw [V, W, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  rfl

/-- The parameters for the single-axis factors. The powers of Y are recorded
by the outer power series and the total degree in p,q,E by the inner one. -/
structure Input (R : Type*) where
  a₀ : R
  M : R
  B : R
  ρ : R
  ℓ : R
  p : R
  q : R
  E : R

namespace Input
variable (D : Input R)

def w (i : Fin 3) : Phases R := const (1 + D.a₀) - V i
def S (i : Fin 3) : Phases R := (D.w i - const 2)^2 * W i
def pair (i j : Fin 3) : Phases R := (D.w i - D.w j)^2 * (W i * W j)

theorem w_bound (i : Fin 3) : Bounded (D.w i) 0 := by
  rw [w, sub_eq_add_neg]
  exact (cc _).add (vc _).neg

theorem S_bound (i : Fin 3) : Bounded (D.S i) 1 := by
  rw [S, sub_eq_add_neg]
  exact (((D.w_bound i).add (cc _).neg).pow 2).mul (wc i)

theorem pair_identity (i j : Fin 3) :
    D.pair i j = V i * W j + V j * W i - (1+1) := by
  unfold pair w
  linear_combination (V i * W j - 2 * V j * W j) * (VW (R := R) i) +
    (V j * W i - 2) * (VW (R := R) j)

theorem pair_bound (i j : Fin 3) : Bounded (D.pair i j) 1 := by
  rw [pair_identity, sub_eq_add_neg]
  exact (((vc i).mul (wc j)).add ((vc j).mul (wc i))).add
    (((bounded_one.add bounded_one).mono (Nat.zero_le _)).neg)

/-- Terms of total p,E,q-degree zero or one. -/
def zeroTerm (t : Phases R) : Double R := C (C t)
def firstTerm (t : Phases R) : Double R := C (C t * X)

theorem zeroTerm_bound {t : Phases R} (ht : Bounded t 0) : Good (zeroTerm t) :=
  good_C (low_C ht)

theorem firstTerm_bound {t : Phases R} (ht : Bounded t 1) : Good (firstTerm t) :=
  good_C (low_once ht)

def L (i : Fin 3) : Double R :=
  1 + X * zeroTerm (const (D.ρ * D.M^2) - const D.M * D.w i)

def H (i : Fin 3) : Double R :=
  D.L i + X * firstTerm
    (const (D.p + 2 * D.ρ * D.E) * D.S i - const (2 * D.p))

def F (i : Fin 3) : Double R :=
  D.L i + X * zeroTerm (const D.B * D.w i + const D.ℓ) +
    X * firstTerm
      (const (D.p + D.q + D.ρ * D.E) * D.S i - const (2 * D.p + 2 * D.q))

def delta (i j k : Fin 3) : Double R :=
  (D.H i - D.F i) * D.F j * D.F k -
    X^2 * firstTerm (const (D.E * (1 - D.a₀)^2) * D.pair i j) * D.F k

/-- The quotient R of the projection formula, including the crossed terms. -/
def quotient : Double R :=
  D.F 0 * D.F 1 * D.F 2 + D.delta 0 1 2 + D.delta 1 2 0 + D.delta 2 0 1

theorem L_good (i : Fin 3) : Good (D.L i) := by
  unfold L
  refine good_one.add (good_X.mul (zeroTerm_bound ?_))
  rw [sub_eq_add_neg]
  exact (cc _).add ((cc _).mul (D.w_bound i)).neg

theorem H_good (i : Fin 3) : Good (D.H i) := by
  unfold H
  refine (D.L_good i).add (good_X.mul (firstTerm_bound ?_))
  rw [sub_eq_add_neg]
  exact ((cc _).mul (D.S_bound i)).add ((cc _).mono (Nat.zero_le _)).neg

theorem F_good (i : Fin 3) : Good (D.F i) := by
  unfold F
  refine ((D.L_good i).add (good_X.mul
    (zeroTerm_bound (((cc _).mul (D.w_bound i)).add (cc _))))).add
    (good_X.mul (firstTerm_bound ?_))
  rw [sub_eq_add_neg]
  exact ((cc _).mul (D.S_bound i)).add ((cc _).mono (Nat.zero_le _)).neg

theorem delta_good (i j k : Fin 3) : Good (D.delta i j k) :=
  ((((D.H_good i).sub (D.F_good i)).mul (D.F_good j)).mul (D.F_good k)).sub
    (((good_X.pow 2).mul (firstTerm_bound ((cc _).mul (D.pair_bound i j)))).mul (D.F_good k))

theorem quotient_good : Good D.quotient :=
  (((((D.F_good 0).mul (D.F_good 1)).mul (D.F_good 2)).add (D.delta_good 0 1 2)).add
    (D.delta_good 1 2 0)).add (D.delta_good 2 0 1)

theorem quotient_constant : constantCoeff D.quotient = 1 := by
  simp [quotient, delta, F, H, L]

/-- At all Y-degrees, a term of total p,E,q-degree n in the logarithm
has at most n powers of the inverted phases, counted with multiplicity. -/
theorem log_bound [Algebra ℚ R] (y n : ℕ) :
    Bounded (coeff n (coeff y (logOf D.quotient))) n :=
  D.quotient_good.log D.quotient_constant y n

/-- Vanishing of every coefficient below the active-axis count. -/
theorem log_active_order [Algebra ℚ R] (y n m : ℕ)
    (hn : n < m) (hm : m ≤ 3) (f : R⟦X⟧ →+* R) :
    active (f ∘ omegaSeries R) (f ∘ xi R) (coeff n (coeff y (logOf D.quotient))) m = 0 :=
  J_vanish f (D.log_bound y n) hn hm

end Input
end Turns.Reversal.ProjectionMoments
