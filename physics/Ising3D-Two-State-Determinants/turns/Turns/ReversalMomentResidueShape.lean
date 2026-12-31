import Turns.Decay

/-!
# Outer Laurent coefficients at the last pole

The leading coefficients in the two phase directions agree. We bound
phase degree separately from series degree. In the factorization
`V²(D+V)(D-V)F^a` the factor `D+V` has no phase at all, giving the
bound `3+2a` instead of `4+2a` on phase degree.
-/

noncomputable section
namespace Turns.LastPole
open scoped LaurentPolynomial PowerSeries
open PowerSeries

abbrev Phase (K : Type*) [Field K] := LaurentPolynomial K
variable {K : Type*} [Field K]

def tri (u v : K) : Phase K :=
  AddMonoidAlgebra.single 0 u + AddMonoidAlgebra.single 1 v + AddMonoidAlgebra.single (-1) v

theorem tri_coeff (u v : K) (j : ℤ) :
    (tri u v).coeff j = (if 0 = j then u else 0) + (if 1 = j then v else 0) +
      (if -1 = j then v else 0) := by
  simp only [tri, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

def D (e : K) : (Phase K)⟦X⟧ := 1 + C (tri (2*e) e) * X^2
def V (e b γ : K) : (Phase K)⟦X⟧ :=
  C (LaurentPolynomial.C b) * X + C (tri (γ+2*e) (-e)) * X^2
def F (e b γ : K) := D e ^ 2 + V e b γ ^ 2
def H (e b γ : K) (a : ℕ) := V e b γ ^ 2 * (D e ^ 2 - V e b γ ^ 2) * F e b γ ^ a

def psi (e b γ : K) (G : (Phase K)⟦X⟧) :=
  V e b γ ^ 2 * (D e ^ 2 - V e b γ ^ 2) * G ^ 3

/-- Constant phase term at the specified z-degree. -/
def ct (P : (Phase K)⟦X⟧) (d : ℕ) := (coeff d P).coeff 0

/-- Coefficient of the phase monomial of exponent `j`, as a linear projection. -/
def proj (j : ℤ) : Phase K →+ K where
  toFun x := x.coeff j
  map_add' _ _ := rfl
  map_zero' := rfl

theorem proj_apply (i : ℤ) (x : Phase K) : proj i x = x.coeff i := rfl

/-- Maximal phase degree m. The coefficients at phase ±m vanish below
z-degree 2m and have value c in that degree. -/
structure Shape (P : (Phase K)⟦X⟧) (d m : ℕ) (c : K) : Prop where
  height : ∀ i > d, coeff i P = 0
  width : ∀ (i : ℕ) (j : ℤ), m < j.natAbs → (coeff i P).coeff j = 0
  edge : ∀ (i : ℕ) (j : ℤ), i ≤ 2*m → j.natAbs = m →
    (coeff i P).coeff j = if i = 2*m then c else 0

namespace Shape

variable {P Q : (Phase K)⟦X⟧} {d f m n : ℕ} {c r : K}

theorem add (hp : Shape P d m c) (hq : Shape Q d m r) :
    Shape (P+Q) d m (c+r) := by
  constructor
  · intro i hi
    rw [map_add, hp.height i hi, hq.height i hi, zero_add]
  · intro i j hj
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.width i j hj,
      hq.width i j hj, zero_add]
  · intro i j hi hj
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.edge i j hi hj,
      hq.edge i j hi hj]
    split <;> simp

theorem neg (hp : Shape P d m c) : Shape (-P) d m (-c) := by
  constructor
  · intro i hi
    rw [map_neg, hp.height i hi, neg_zero]
  · intro i j hj
    rw [map_neg, ← proj_apply, map_neg, proj_apply, hp.width i j hj, neg_zero]
  · intro i j hi hj
    rw [map_neg, ← proj_apply, map_neg, proj_apply, hp.edge i j hi hj]
    split <;> simp

theorem wider (hp : Shape P d m c) (hd : d ≤ f) (hm : m < n) : Shape P f n 0 where
  height i hi := hp.height i (by omega)
  width i j hj := hp.width i j (by omega)
  edge i j _ hj := by simp [hp.width i j (by omega)]

private theorem at_edge (hp : Shape P d m c) (hq : Shape Q f n r)
    (i l : ℕ) (j : ℤ) (hj : j.natAbs = m+n) :
    (coeff i P * coeff l Q).coeff j =
      (coeff i P).coeff (if j < 0 then -(m : ℤ) else m) *
      (coeff l Q).coeff (if j < 0 then -(n : ℤ) else n) := by
  let a : ℤ := if j < 0 then -(m : ℤ) else m
  have hs : -a + j = if j < 0 then -(n : ℤ) else (n : ℤ) := by
    dsimp [a]
    split <;> omega
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Finset.sum_eq_single a, hs]
  · intro k hk hka
    have hk' := Finsupp.mem_support_iff.mp hk
    have hm : k.natAbs ≤ m := le_of_not_gt fun h => hk' (hp.width i k h)
    rw [hq.width l _ (by dsimp [a] at hka; split at hka <;> omega), mul_zero]
  · intro ha
    rw [Finsupp.notMem_support_iff.mp ha, zero_mul]

theorem mul (hp : Shape P d m c) (hq : Shape Q f n r) :
    Shape (P*Q) (d+f) (m+n) (c*r) := by
  constructor
  · intro i hi
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p h
    have := Finset.mem_antidiagonal.mp h
    by_cases ht : d < p.1
    · rw [hp.height _ ht, zero_mul]
    rw [hq.height _ (by omega), mul_zero]
  · intro i j hj
    rw [← proj_apply, coeff_mul, map_sum]
    apply Finset.sum_eq_zero
    intro p _
    rw [proj_apply, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finsupp.mem_support_iff.mp hk
    have hm : k.natAbs ≤ m := le_of_not_gt fun h => hk' (hp.width _ k h)
    rw [hq.width _ _ (by omega), mul_zero]
  · intro i j hi hj
    rw [← proj_apply, coeff_mul, map_sum]
    have h₁ : (if j < 0 then -(m : ℤ) else m).natAbs = m := by split <;> simp
    have h₂ : (if j < 0 then -(n : ℤ) else n).natAbs = n := by split <;> simp
    have hzero (p : ℕ × ℕ) (he : p.1 + p.2 = i)
        (hne : p ≠ (2*m,2*n)) : proj j (coeff p.1 P * coeff p.2 Q) = 0 := by
      rw [proj_apply, at_edge hp hq _ _ _ hj]
      by_cases h : p.1 < 2*m
      · rw [hp.edge _ _ h.le h₁, ite_eq_right h.ne, zero_mul]
      have h' : p.2 < 2*n := by by_contra! hh; exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [hq.edge _ _ h'.le h₂, ite_eq_right h'.ne, mul_zero]
    split
    next he =>
      rw [Finset.sum_eq_single (2*m,2*n), proj_apply, at_edge hp hq _ _ _ hj]
      · simp [hp.edge _ _ le_rfl h₁, hq.edge _ _ le_rfl h₂]
      · exact fun p h => hzero p (Finset.mem_antidiagonal.mp h)
      · simp [Finset.mem_antidiagonal, he, mul_add]
    next he =>
      apply Finset.sum_eq_zero
      intro p h
      have hh := Finset.mem_antidiagonal.mp h
      apply hzero p hh
      intro hp'
      rw [hp'] at hh
      dsimp at hh
      omega

theorem constant (u : K) (f : ℕ) :
    Shape (C (LaurentPolynomial.C u)) f 0 u := by
  constructor
  · intro i hi
    rw [coeff_C, ite_eq_right (by omega)]
  · intro i j hj
    rw [coeff_C]
    split
    · rw [LaurentPolynomial.C_apply, ite_eq_right (by omega)]
    · rfl
  · intro i j hi hj
    simp [show i = 0 by omega, show j = 0 by omega, LaurentPolynomial.C_apply]

theorem one (f : ℕ) : Shape (1 : (Phase K)⟦X⟧) f 0 1 := by simpa using constant (1 : K) f

theorem pow (hp : Shape P d m c) (a : ℕ) :
    Shape (P^a) (a*d) (a*m) (c^a) := by
  induction a with
  | zero => simpa using one (K := K) 0
  | succ a ih => rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]; exact ih.mul hp

theorem active (u v : K) : Shape (C (tri u v) * X^2) 2 1 v := by
  constructor
  · intro i hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro i j hj
    rw [coeff_C_mul_X_pow]
    split
    · simp [tri_coeff, show (0:ℤ) ≠ j by omega,
        show (1:ℤ) ≠ j by omega, show (-1:ℤ) ≠ j by omega]
    · rfl
  · intro i j hi hj
    have : j = 1 ∨ j = -1 := by omega
    rw [coeff_C_mul_X_pow]
    split <;> rcases this with rfl | rfl <;> simp_all [tri_coeff]

theorem inactive (u : K) (k : ℕ) (hk : 0 < k) (hu : k ≤ 2) :
    Shape (C (LaurentPolynomial.C u) * X^k) 2 0 0 := by
  constructor
  · intro i hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro i j hj
    rw [coeff_C_mul_X_pow]
    split
    · rw [LaurentPolynomial.C_apply, ite_eq_right (by omega)]
    · rfl
  · intro i j hi _
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    split <;> rfl

end Shape

theorem shape_D (e : K) : Shape (D e) 2 1 e := by
  have h := ((Shape.one (K := K) 2).wider le_rfl (by decide : 0 < 1)).add
    (Shape.active (2*e) e)
  rwa [zero_add] at h

theorem shape_V (e b γ : K) : Shape (V e b γ) 2 1 (-e) := by
  have h := ((Shape.inactive b 1 (by decide) (by decide)).wider le_rfl (by decide : 0 < 1)).add
    (Shape.active (γ+2*e) (-e))
  rw [zero_add, pow_one] at h
  exact h

theorem shape_F (e b γ : K) : Shape (F e b γ) 4 2 (2*e^2) := by
  have h := ((shape_D e).pow 2).add ((shape_V e b γ).pow 2)
  rw [neg_sq, ← two_mul] at h
  exact h

theorem tri_cancel (u v e : K) :
    tri u e + tri v (-e) = LaurentPolynomial.C (u+v) := by
  ext j
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, tri_coeff, tri_coeff,
    LaurentPolynomial.C_apply]
  split_ifs <;> first | omega | ring

theorem shape_sum (e b γ : K) : Shape (D e + V e b γ) 2 0 1 := by
  have h := ((Shape.one (K := K) 2).add (Shape.inactive b 1 (by decide) (by decide))).add
    (Shape.inactive (2*e + (γ+2*e)) 2 (by decide) (by decide))
  rw [add_zero, add_zero, pow_one, ← tri_cancel _ _ e, map_add] at h
  unfold D V
  convert h using 1
  ring

theorem shape_H (e b γ : K) (a : ℕ) :
    Shape (H e b γ a) (8 + 4*a) (3 + 2*a) (2*e^3*(2*e^2)^a) := by
  have h := ((((shape_V e b γ).pow 2).mul (shape_sum e b γ)).mul
    ((shape_D e).add (shape_V e b γ).neg)).mul ((shape_F e b γ).pow a)
  unfold H
  convert h using 1 <;> ring

end Turns.LastPole
