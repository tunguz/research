import Turns.CycleTraceKernel

/-!
# Pole bound of the marked trace

A marked first-state factor costs one extra power of τ. Marking a slow factor
costs none. The extremal coefficient is obtained by multiplying the extremal
coefficients on the three axes, including those without first-state visits.
-/

noncomputable section

namespace Turns.Leading.TraceWord

open scoped Polynomial LaurentPolynomial PowerSeries
open Finset

def Lower (p : ℤ[T;T⁻¹]) (i : ℤ) := ∀ d < i, p.coeff d = 0

variable {p q : ℤ[T;T⁻¹]} {i j : ℤ}

lemma Lower.mem (h : Lower p i) {d : ℤ} (hd : d ∈ p.coeff.support) : i ≤ d :=
  le_of_not_gt fun hl => Finsupp.mem_support_iff.mp hd (h d hl)

lemma Lower.mul (hp : Lower p i) (hq : Lower q j) : Lower (p*q) (i+j) := by
  intro d hd
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply sum_eq_zero
  intro m hm
  rw [Finsupp.sum]
  apply sum_eq_zero
  intro n hn
  have := hp.mem hm
  have := hq.mem hn
  exact ite_eq_right (by omega)

lemma Lower.top (hp : Lower p i) (hq : Lower q j) :
    (p*q).coeff (i+j) = p.coeff i * q.coeff j := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, sum_eq_single i]
  · rw [Finsupp.sum, sum_eq_single j, ite_eq_left rfl]
    · intro n _ hne
      exact ite_eq_right (by omega)
    · intro hj
      rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
      simp
  · intro m hm hne
    rw [Finsupp.sum]
    apply sum_eq_zero
    intro n hn
    have := hp.mem hm
    have := hq.mem hn
    exact ite_eq_right (by omega)
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi]
    simp

lemma lower_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹]) (b : ι → ℤ)
    (h : ∀ t, Lower (f t) (b t)) :
    Lower (∏ t ∈ s, f t) (∑ t ∈ s, b t) ∧
    (∏ t ∈ s, f t).coeff (∑ t ∈ s, b t) = ∏ t ∈ s, (f t).coeff (b t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    rw [show (1 : ℤ[T;T⁻¹]) = AddMonoidAlgebra.single 0 1 from rfl]
    constructor
    · intro d hd
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]
    · simp
  | @insert t s ht ih =>
    rw [prod_insert ht, sum_insert ht, prod_insert ht]
    exact ⟨(h t).mul ih.left, ((h t).top ih.left).trans (by rw [ih.right])⟩

lemma lower_poly (p : ℤ[X]) : Lower p.toLaurent 0 := by
  intro d hd
  rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
  rintro hm
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm
  change (i : ℤ) = d at hi
  omega

lemma toLaurent_zero (p : ℤ[X]) : p.toLaurent.coeff 0 = Polynomial.constantCoeff p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, map_add]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.constantCoeff_apply,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

lemma lower_integrate (t : Bool) (a : ℕ) (p : Phase) (h : ∀ m, Lower (axisPart t a m) i) :
    Lower (integrate t a p) i := by
  intro d hd
  rw [integrate, Polynomial.sum_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro m _
  exact ((lower_poly _).mul (h m)) d (by omega)

lemma top_integrate (t : Bool) (a : ℕ) (p : Phase) (h : ∀ m, Lower (axisPart t a m) i) :
    (integrate t a p).coeff i =
      ∑ m ∈ p.support, Polynomial.constantCoeff (p.coeff m) * (axisPart t a m).coeff i := by
  rw [integrate, Polynomial.sum_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl (fun m _ => ?_)
  simpa only [zero_add, toLaurent_zero] using (lower_poly (p.coeff m)).top (h m)

variable {n : ℕ}

lemma fastRoot_pos {w : Word n} {j : Fin 3} (h : fastRoot w j = true) : 0 < a w j := by
  rw [a, card_pos]
  exact ⟨0, mem_filter.mpr ⟨mem_univ _, of_decide_eq_true h⟩⟩

lemma axisBound (w : Word n) (j : Fin 3) (m : ℕ) :
    Lower (axisPart (fastRoot w j) (a w j) m) (-((bound w j) : ℤ)) := by
  intro i hi
  unfold axisPart
  unfold bound at hi
  split
  next he =>
    have := fastRoot_pos he
    rw [he, Bool.toNat_true] at hi
    exact axisCTDeriv_bound ℤ _ _ _ this (by omega)
  next he =>
    rw [Bool.eq_false_iff.mpr he, Bool.toNat_false] at hi
    exact axisCT_bound ℤ _ _ _ (by omega)

lemma kernelBound (i : Index) :
    Lower (kernel i) (-(∑ j, (bound i.2.1.val j : ℤ))) ∧
    (kernel i).coeff (-(∑ j, (bound i.2.1.val j : ℤ))) =
      ∏ j, (axisKernel i.2.1.val j (i.2.2 j)).coeff (-(bound i.2.1.val j : ℤ)) := by
  rw [← Finset.sum_neg_distrib]
  exact lower_prod _ _ _ (fun j => lower_integrate _ _ _ (axisBound i.2.1.val j))

end Turns.Leading.TraceWord
