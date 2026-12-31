import Turns.ReversalMomentCone
import Mathlib.Algebra.Module.Rat

/-!
# Marker degree on the specialized symbol

With x, j and q zero, every remaining parameter carries at least one
power of w. All D and τ factors cost zero in this grading. Therefore the
coefficient of marker degree m has no w power below m. This survives the
finite logarithm formula degree by degree, over a rational algebra.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries LastPole.Tensor

namespace MarkerDegree

variable {R : Type*} [CommRing R]

def Lower (m : ℕ) (P : Ph R) : Prop :=
  ∀ i ∈ P.coeff.support, (m : ℤ) ≤ i.1

variable {m n : ℕ} {P Q : Ph R}

theorem zero (m : ℕ) : Lower m (0 : Ph R) := by simp [Lower]

theorem single (i : Ix) (r : R) (h : (m : ℤ) ≤ i.1) :
    Lower m (AddMonoidAlgebra.single i r) := by
  intro j hj
  rw [AddMonoidAlgebra.coeff_single] at hj
  have hj' : j = i := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
  rwa [hj']

theorem Lower.add (hp : Lower m P) (hq : Lower m Q) : Lower m (P+Q) := by
  intro i hi
  by_contra h
  have hP := Finsupp.notMem_support_iff.mp (fun h' => h (hp i h'))
  have hQ := Finsupp.notMem_support_iff.mp (fun h' => h (hq i h'))
  exact Finsupp.mem_support_iff.mp hi (by simp [hP,hQ])

theorem Lower.neg (hp : Lower m P) : Lower m (-P) := by
  intro i hi
  apply hp
  simpa using hi

theorem Lower.mul (hp : Lower m P) (hq : Lower n Q) : Lower (m+n) (P*Q) := by
  intro e he
  by_contra h
  apply Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  apply ite_eq_right
  rintro rfl
  apply h
  rw [Nat.cast_add, Prod.fst_add]
  exact add_le_add (hp i hi) (hq j hj)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ph R}
    (h : ∀ i ∈ s, Lower m (f i)) : Lower m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

def sub (R : Type*) [CommRing R] : Subring (S R) where
  carrier := {F | ∀ m, Lower m (coeff m F)}
  zero_mem' := by
    intro m
    rw [map_zero]
    exact zero _
  one_mem' := by
    intro m
    rw [coeff_one]
    split
    · subst m
      exact single 0 1 (by decide)
    · exact zero _
  add_mem' := by
    intro A B hA hB m
    rw [map_add]
    exact (hA m).add (hB m)
  neg_mem' := by
    intro A hA m
    rw [map_neg]
    exact (hA m).neg
  mul_mem' := by
    intro A B hA hB m
    rw [coeff_mul]
    apply sum
    intro i hi
    rw [← Finset.mem_antidiagonal.mp hi]
    exact (hA i.1).mul (hB i.2)

theorem log_mem [Algebra ℚ R] {A : S R} (ha : A ∈ sub R) (h₀ : constantCoeff A = 1) :
    logOf A ∈ sub R := by
  intro m
  have h := Axis.coeff_log_complement (1-A) (by simp [h₀]) m
  rw [sub_sub_cancel] at h
  rw [h]
  refine sum fun i _ => ?_
  have hi : (1-A)^i ∈ sub R := (sub R).pow_mem ((sub R).sub_mem (sub R).one_mem ha) i
  have hp : Lower m (coeff m ((1-A)^i)) := hi m
  have hm := (single (m:=0) 0 (algebraMap ℚ R (-1 / (i:ℚ))) (by decide)).mul hp
  rw [zero_add] at hm
  exact hm

theorem v_mem (i : Ix) (hi : 0 ≤ i.1) : v i ∈ sub R := by
  intro m
  rw [v, coeff_C]
  split
  · subst m
    exact single _ _ (by simpa using hi)
  · exact zero _

theorem weighted (a : R) : w * scalar a ∈ sub R := by
  rw [w, v, scalar, ← mul_assoc, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  intro m
  rw [coeff_C_mul, coeff_X]
  split
  · subst m
    rw [mul_one]
    exact single _ _ (by decide)
  · rw [mul_zero]; exact zero _

theorem weighted_two (a : R) : w^2 * scalar a ∈ sub R := by
  rw [sq, mul_assoc]
  exact (sub R).mul_mem (v_mem _ (by decide)) (weighted a)

private theorem a {P Q : S R} (h : P ∈ sub R) (g : Q ∈ sub R) : P+Q ∈ sub R :=
  (sub R).add_mem h g
private theorem s {P Q : S R} (h : P ∈ sub R) (g : Q ∈ sub R) : P-Q ∈ sub R :=
  (sub R).sub_mem h g
private theorem t {P Q : S R} (h : P ∈ sub R) (g : Q ∈ sub R) : P*Q ∈ sub R :=
  (sub R).mul_mem h g
private theorem sq_mem {P : S R} (h : P ∈ sub R) : P^2 ∈ sub R := (sub R).pow_mem h _
private theorem two_mem : (2:S R) ∈ sub R := ofNat_mem (sub R) 2

theorem tensor_mem {h u d : Fin 3 → S R} {e δ : S R} (hh : ∀ i, h i ∈ sub R)
    (hu : ∀ i, u i ∈ sub R) (hd : ∀ i, d i ∈ sub R) (he : e ∈ sub R) (hδ : δ ∈ sub R) :
    numerator h u d e δ ∈ sub R := by
  have f (i j k : Fin 3) := t (t (hh i) (hu j)) (hu k)
  have v' (i j k : Fin 3) := t (sq_mem (s (hd i) (hd j))) (a (hh k) (hu k))
  exact s (s (s (t (t (hh 0) (hh 1)) (hh 2))
    (a (a (f 0 1 2) (f 1 2 0)) (f 2 0 1))) (t (t (t two_mem (hu 0)) (hu 1)) (hu 2)))
    (t (t he hδ) (a (a (v' 0 1 2) (v' 1 2 0)) (v' 2 0 1)))

theorem symbol_mem (p e g b : R) : symbol 0 0 0 p e g b ∈ sub R := by
  have hd (i : Fin 3) : D i ∈ sub R := v_mem _ (by fin_cases i <;> decide)
  have hn (i : Fin 3) : invD i ∈ sub R := v_mem _ (by fin_cases i <;> decide)
  have ht : τ ∈ sub R := v_mem _ (by decide)
  have hz : scalar (0:R) ∈ sub R := by simp [scalar]
  have ho := (sub R).one_mem
  have hd' (i : Fin 3) : Dx (scalar 0) τ (D i) ∈ sub R :=
    a (a (sq_mem (s ho hz)) (t (t hz (s ho hz)) ht)) (t hz (hd i))
  have hw (i : Fin 3) : Wn τ (D i) ∈ sub R :=
    a (s (sq_mem ht) (t (t two_mem (s two_mem ht)) (hd i))) (sq_mem (hd i))
  have hd'' (i : Fin 3) := a (hd' i) (t (t two_mem hz) (s ho ht))
  have hp := weighted_two p
  have he := weighted_two e
  rw [symbol]
  refine t (t (t (hn 0) (hn 1)) (hn 2)) (tensor_mem ?_ ?_ hd he ?_)
  · intro i
    exact a (a (a (t (hd i) (hd' i))
      (t (t (a (t two_mem hp) (t (ofNat_mem (sub R) 8) he)) (s ho ht)) (hd'' i)))
      (t (a hp (t two_mem he)) (hw i)))
      (t hz (s (a (sq_mem ht) (sq_mem (hd i))) (t two_mem (hd i))))
  · intro i
    exact a (t (a (t (t two_mem (weighted_two g)) (s ho ht))
      (t (weighted b) (s ht (hd i)))) (hd'' i)) (t (s hz he) (hw i))
  · exact a (a ho (t (s (t (ofNat_mem (sub R) 4) hz) (t two_mem (sq_mem hz))) (s ho ht)))
      (t (sq_mem (a (sq_mem hz) (t two_mem hz))) (sq_mem (s ho ht)))

end MarkerDegree

theorem even_support {K : Type*} [Field K] [CharZero K] (p e g b : K) (m : ℕ) (i : Ix)
    (hi : i ∈ (coeff m (logOf (symbol 0 0 0 p e g b))).coeff.support) :
    (m : ℤ) ≤ i.1 :=
  MarkerDegree.log_mem (MarkerDegree.symbol_mem p e g b) (symbol_const _ _ _ _ _ _ _) m i hi

end Turns.ReversalMoment.Cone
