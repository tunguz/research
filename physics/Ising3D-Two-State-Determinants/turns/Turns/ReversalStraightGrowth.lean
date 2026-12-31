import Turns.ReversalStraightTransfer
import Turns.ReversalStraightTensor
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The degree bound at infinity for the straight chart

Use τ = 1 − Y as the Laurent variable. A second symbol tracks Y⁻¹ and is
cleared only after taking the projected coefficient. Thus we never require a
convergence statement about a rearrangement of a Laurent expansion.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial
open Finset

variable {K : Type*} [CommRing K] {x y : K[T;T⁻¹]} {m n : ℤ}

def Y (K : Type*) [CommRing K] : K[T;T⁻¹] := 1 - LaurentPolynomial.T 1

/-- Upper bound on the τ-exponents, also useful for negative cutoffs. -/
def Cut (n : ℤ) (x : K[T;T⁻¹]) : Prop := ∀ k, n < k → x.coeff k = 0

namespace Cut
theorem mono (h : Cut n x) (hn : n ≤ m) : Cut m x :=
  fun k hk => h k (hn.trans_lt hk)

theorem zero : Cut n (0 : K[T;T⁻¹]) := by
  intro k _
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]

theorem const (c : K) : Cut 0 (LaurentPolynomial.C c) := by
  intro k hk
  change (AddMonoidAlgebra.single (0:ℤ) c).coeff k = 0
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right hk.ne]

theorem one : Cut 0 (1 : K[T;T⁻¹]) := by simpa using const (1:K)

theorem term (k : ℤ) : Cut k (LaurentPolynomial.T k : K[T;T⁻¹]) := by
  intro j hj
  change (AddMonoidAlgebra.single k (1:K)).coeff j = 0
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right hj.ne]

theorem add (h : Cut n x) (g : Cut n y) : Cut n (x + y) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h k hk,g k hk,zero_add]

theorem sub (h : Cut n x) (g : Cut n y) : Cut n (x - y) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,h k hk,g k hk,sub_zero]

theorem ycut : Cut 1 (Y K) := (one.mono (by decide : (0:ℤ) ≤ 1)).sub (term 1)

theorem mul (h : Cut n x) (g : Cut m y) : Cut (n+m) (x * y) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  dsimp only
  split
  · by_cases hi : n < i
    · rw [h i hi,zero_mul]
    · rw [g j (by omega),mul_zero]
  · rfl

theorem pow (h : Cut n x) (k : ℕ) : Cut (n*k) (x^k) := by
  induction k with
  | zero => simp only [Nat.cast_zero,mul_zero,pow_zero]; exact one
  | succ k ih =>
    rw [Nat.cast_succ,mul_add,mul_one,pow_succ]
    exact ih.mul h

theorem yp (k : ℕ) : Cut k (Y K ^ k) := by simpa using (ycut (K:=K)).pow k

theorem sum {ι : Type*} (s : Finset ι) (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, Cut n (f i)) :
    Cut n (∑ i ∈ s, f i) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  exact sum_eq_zero fun i hi => h i hi k hk


/-- Clearing one power of Y is reversible. A hypothetical high coefficient
of x would propagate forever, impossible for a Laurent polynomial. -/
theorem cancel_y (h : Cut (n+1) (x * Y K)) : Cut n x := by
  intro k hk
  have hs : ∀ a : ℕ, x.coeff (k + a) = x.coeff k := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ,← add_assoc,← ih]
      have he := h (k + a + 1) (by omega)
      rw [Y,mul_sub,mul_one,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at he
      have hT : (x * LaurentPolynomial.T 1).coeff (k + a + 1) = x.coeff (k + a) := by
        change (x * AddMonoidAlgebra.single (1:ℤ) 1).coeff (k + a + 1) = _
        rw [AddMonoidAlgebra.coeff_mul_single_apply,add_neg_cancel_right,mul_one]
      exact (sub_eq_zero.mp he).trans hT
  obtain ⟨b,hb⟩ := x.coeff.support.bddAbove
  rw [← hs ((b-k).toNat+1),← Finsupp.notMem_support_iff]
  intro hm
  have := hb hm
  omega

theorem cancel_pow (k : ℕ) (h : Cut (n+k) (x * Y K ^ k)) : Cut n x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,pow_succ,← mul_assoc] at h
    exact ih h.cancel_y

theorem trunc {k : ℕ} (h : Cut k x) : (LaurentPolynomial.trunc x).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun i hi => h i (by omega)

end Cut

/-! The two exponents of an active phase are recorded separately. This
keeps every finite Taylor approximation polynomial, including all poles. -/

abbrev Index := Fin 16 →₀ ℕ
abbrev Ring (K : Type*) [CommRing K] := MvPolynomial (Fin 16) K[T;T⁻¹]

def wd (u : Index) : ℕ := u 0 + u 1 + u 2 + u 5 + u 6

theorem wd_add (u v : Index) : wd (u+v) = wd u + wd v := by
  simp only [wd,Finsupp.add_apply]
  omega

def Good (f : Ring K) : Prop :=
  ∀ u, Cut (wd u) (f.coeff u)

namespace Good
open MvPolynomial
variable {f g : Ring K}

theorem zero : Good (0 : Ring K) := by
  intro u; exact Cut.zero

theorem add (h : Good f) (j : Good g) : Good (f+g) :=
  fun u => (h u).add (j u)

theorem sub (h : Good f) (j : Good g) : Good (f-g) :=
  fun u => (h u).sub (j u)

theorem neg (h : Good f) : Good (-f) := by simpa using zero.sub h

theorem mul (h : Good f) (j : Good g) : Good (f*g) := by
  intro u
  rw [coeff_mul]
  refine Cut.sum _ _ fun i hi => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi,wd_add,Nat.cast_add]
  exact (h _).mul (j _)

theorem c {a : K[T;T⁻¹]} (h : Cut 0 a) : Good (C a : Ring K) := by
  intro u; rw [coeff_C]; split
  · exact h.mono (by omega)
  · exact Cut.zero

theorem one : Good (1 : Ring K) := by simpa using c (Cut.one (K:=K))

theorem number (n : ℕ) : Good (n : Ring K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add one

theorem two : Good (2 : Ring K) := by simpa using number (K:=K) 2
theorem four : Good (4 : Ring K) := by simpa using number (K:=K) 4
theorem eight : Good (8 : Ring K) := by simpa using number (K:=K) 8

theorem pow (h : Good f) (j : ℕ) : Good (f^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one
  | succ j ih => rw [pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Ring K) (h : ∀ i ∈ s, Good (f i)) :
    Good (∑ i ∈ s, f i) := by
  intro u; rw [coeff_sum]
  exact Cut.sum _ _ fun i hi => h i hi u

theorem var (j : Fin 16) : Good (X j : Ring K) := by
  intro u
  rw [coeff_X]
  split
  · exact Cut.one.mono (by omega)
  · exact Cut.zero

theorem yx (j : Fin 16) (hj : wd (Finsupp.single j 1) = 1) :
    Good (C (Y K) * X j : Ring K) := by
  intro u
  rw [coeff_C_mul,coeff_X]
  split
  · subst u
    rw [hj,mul_one,Nat.cast_one]
    exact Cut.ycut
  · rw [mul_zero]
    exact Cut.zero

theorem yt : Good (C (Y K * LaurentPolynomial.T (-1)) : Ring K) := by
  apply c
  simpa using (Cut.ycut (K:=K)).mul (Cut.term (-1))

end Good

def good (K : Type*) [CommRing K] : Subring (Jet.Ring K) where
  carrier := {f | Good f}
  add_mem' h j := Good.add h j
  mul_mem' h j := Good.mul h j
  neg_mem' h := Good.neg h
  zero_mem' := Good.zero
  one_mem' := Good.one

end Turns.Reversal.Straight.Infinity.Jet
