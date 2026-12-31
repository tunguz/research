import Turns.ReversalStraightSubstituteLaurent
import Turns.ReversalMomentAxisLaurent
import Turns.DecayDerivative

/-! # From Laurent-log terms to the required divided derivative rows

Every marked phase of exponent -n costs 2n-1 powers of 1-X. Clearing
negative powers of X does not increase that cost. We derive the bound
over a commutative ring to keep residue and characteristic-zero identities
separate.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open scoped LaurentPolynomial Polynomial PowerSeries
open PowerSeries ReversalMoment ProjectionMoments
open LaurentPolynomial (T)

variable {R : Type*} [CommRing R]

def AtMost (n : ℕ) (z : R⟦X⟧) : Prop := ∃ P : R[X], (1-X : R⟦X⟧)^n*z = (↑P : R⟦X⟧)

namespace AtMost
variable {m n : ℕ} {z w : R⟦X⟧}

theorem poly (P : R[X]) : AtMost n (↑P : R⟦X⟧) :=
  ⟨(1-Polynomial.X)^n*P, by simp⟩

theorem zero : AtMost n (0 : R⟦X⟧) := by simpa using poly (n:=n) (0:R[X])

theorem add (hz : AtMost n z) (hw : AtMost n w) : AtMost n (z+w) := by
  obtain ⟨P,hP⟩ := hz
  obtain ⟨Q,hQ⟩ := hw
  exact ⟨P+Q, by rw [mul_add,hP,hQ,Polynomial.coe_add]⟩

theorem mul (hz : AtMost n z) (hw : AtMost m w) : AtMost (n+m) (z*w) := by
  obtain ⟨P,hP⟩ := hz
  obtain ⟨Q,hQ⟩ := hw
  refine ⟨P*Q,?_⟩
  rw [Polynomial.coe_mul,←hP,←hQ,pow_add]
  ring

theorem sum {ι : Type*} {f : ι → R⟦X⟧} (s : Finset ι)
    (h : ∀ i ∈ s, AtMost n (f i)) : AtMost n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R:=R) (n:=n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih (fun a ha => h _ (Finset.mem_insert_of_mem ha)))

theorem mono (h : AtMost n z) (hle : n ≤ m) : AtMost m z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  simpa using h.mul (poly (n:=k) (1 : R[X]))

theorem cancel (h : AtMost n (X^m * z)) : AtMost n z := by
  obtain ⟨P,hP⟩ := h
  rw [mul_left_comm] at hP
  suffices Decay.FiniteTail ((1-X)^n*z) from this.polynomial
  refine ⟨P.natDegree+1,fun j hj => ?_⟩
  rw [←coeff_X_pow_mul _ m j,hP,Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  omega

theorem realize (h : AtMost n z) :
    ∃ f : R[T;T⁻¹], Decay.expand f = z := by
  obtain ⟨P,hP⟩ := h
  refine ⟨LaurentPolynomial.T (-(n:ℤ))*(P.comp (1-Polynomial.X)).toLaurent,?_⟩
  have hu : IsUnit (1-X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  apply (hu.pow n).mul_left_cancel
  rw [←expand_T_nat,←map_mul,←mul_assoc,←LaurentPolynomial.T_add,add_neg_cancel,
    LaurentPolynomial.T_zero,one_mul,Decay.expand_toLaurent,Decay.reflect_twice,
    expand_T_nat,hP]

theorem excludes {f : R[T;T⁻¹]} (h : AtMost n (Decay.expand f)) (hk : n < m) :
    f.coeff (-(m:ℤ)) = 0 := by
  obtain ⟨P,hP⟩ := h
  have hf : f = LaurentPolynomial.T (-(n:ℤ))*(P.comp (1-Polynomial.X)).toLaurent := by
    apply Decay.expand_injective
    have hu : IsUnit (1-X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
    apply (hu.pow n).mul_left_cancel
    rw [←expand_T_nat,←map_mul,←map_mul,←mul_assoc,←LaurentPolynomial.T_add,add_neg_cancel,
      LaurentPolynomial.T_zero,one_mul,Decay.expand_toLaurent,Decay.reflect_twice,
      map_mul,expand_T_nat,hP]
  rw [hf]
  exact shifted_coeff_zero _ (by omega)

def cost (j : ℤ) : ℕ := (2*(-j).toNat)-1

theorem axis (j : ℤ) : AtMost (cost j) (omegaSeries R j) := by
  cases j with
  | ofNat m =>
    change AtMost (cost ↑m) (omegaSeries R ↑m)
    have hm : cost ↑m = 0 := by unfold cost; omega
    rw [hm,omega_nonneg_num]
    exact ⟨_,by rw [pow_zero,one_mul,←expand_reflected,Decay.expand_toLaurent]⟩
  | negSucc m =>
    change AtMost (cost (-(↑(m+1:ℕ):ℤ))) (omegaSeries R (-(↑(m+1:ℕ):ℤ)))
    have hm : cost (-(↑(m+1:ℕ):ℤ)) = 2*m+1 := by unfold cost; omega
    rw [hm]
    exact ⟨_,by rw [omega_neg_num,←expand_reflected,Decay.expand_toLaurent]⟩

theorem triple (j : Fin 3 → ℤ) :
    AtMost (∑ i, cost (j i)) (∏ i, omegaSeries R (j i)) := by
  simp only [Fin.prod_univ_succ,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,
    Finset.sum_empty,add_zero,mul_one]
  exact (axis _).mul ((axis _).mul (axis _))

theorem factor (j : Fin 3 → ℤ) (P : R[X]) (a : ℕ)
    (h : ∑ i, cost (j i) ≤ n+a) :
    AtMost n ((↑P : R⟦X⟧) * (1-X)^a * ∏ i, omegaSeries R (j i)) := by
  obtain ⟨Q,hQ⟩ := (triple (R:=R) j).mono h
  refine ⟨P*Q,?_⟩
  rw [Polynomial.coe_mul,←hQ,pow_add]
  ring

end AtMost
