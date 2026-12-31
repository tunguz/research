import Turns.ReversalProjectionMomentsDegreeZero

/-!
# Explicit a₀ powers in the graded quotient

Keep the power contributed by w separate from the power contributed by
the moment operator. The explicit power is at most the grading order.
This upper bound controls the Laurent shift after extraction.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula RepeatDegree Finset

namespace Explicit
variable {R : Type*} [CommRing R] {m n : ℕ}

abbrev A (R : Type*) [CommRing R] := R⟦X⟧⟦X⟧
def Cap (n : ℕ) (a : A R) := ∀ k, Upper n (coeff k a)
def PhaseCap (n : ℕ) (P : Phases (A R)) := ∀ e, Cap n (P.coeff e)
def Graded (P : First (A R)) := ∀ n, PhaseCap n (coeff n P)
def Valid (P : Double (A R)) := ∀ y, Graded (coeff y P)

variable {a b : A R}

theorem Cap.zero : Cap n (0 : A R) := by
  intro k; rw [map_zero]; exact Upper.zero

theorem Cap.one : Cap n (1 : A R) := by
  intro k; rw [coeff_one]
  split
  · exact Upper.one
  · exact Upper.zero

theorem Cap.C {a : R⟦X⟧} (ha : Upper n a) : Cap n (PowerSeries.C a) := by
  intro k; rw [coeff_C]
  split
  · exact ha
  · exact Upper.zero

theorem Cap.add (ha : Cap n a) (hb : Cap n b) : Cap n (a+b) := by
  intro k; rw [map_add]; exact (ha k).add (hb k)

theorem Cap.neg (ha : Cap n a) : Cap n (-a) := by
  intro k; rw [map_neg]; exact (ha k).neg

theorem Cap.sum {ι : Type*} (s : Finset ι) (f : ι → A R)
    (h : ∀ i ∈ s, Cap n (f i)) : Cap n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Cap.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Cap.mul (ha : Cap m a) (hb : Cap n b) : Cap (m+n) (a*b) := by
  intro k
  rw [coeff_mul]
  intro j hj
  rw [map_sum]
  exact sum_eq_zero fun i _ => ((ha i.1).mul (hb i.2)) j hj

variable {P Q : Phases (A R)}

theorem PhaseCap.zero : PhaseCap n (0 : Phases (A R)) := by
  intro e; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact Cap.zero

theorem PhaseCap.single (e : Exponents) (h : Cap n a) :
    PhaseCap n (AddMonoidAlgebra.single e a) := by
  intro i
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split
  · exact h
  · exact Cap.zero

theorem PhaseCap.neg (h : PhaseCap n P) : PhaseCap n (-P) := fun e => (h e).neg

theorem PhaseCap.add (h : PhaseCap n P) (h' : PhaseCap n Q) : PhaseCap n (P+Q) :=
  fun e => (h e).add (h' e)

theorem PhaseCap.sum {ι : Type*} (s : Finset ι) (f : ι → Phases (A R))
    (h : ∀ i ∈ s, PhaseCap n (f i)) : PhaseCap n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact PhaseCap.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem PhaseCap.mul (h : PhaseCap m P) (h' : PhaseCap n Q) : PhaseCap (m+n) (P*Q) := by
  intro e
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  refine Cap.sum _ _ fun i _ => Cap.sum _ _ fun j _ => ?_
  dsimp only
  split
  · exact (h _).mul (h' _)
  · exact Cap.zero

variable {F G : First (A R)}

theorem Graded.zero : Graded (0 : First (A R)) := by
  intro d; rw [map_zero]; exact PhaseCap.zero

theorem Graded.one : Graded (1 : First (A R)) := by
  intro d; rw [coeff_one]
  split
  · exact PhaseCap.single 0 Cap.one
  · exact PhaseCap.zero

theorem Graded.X : Graded (PowerSeries.X : First (A R)) := by
  intro d; rw [coeff_X]
  split
  · exact PhaseCap.single 0 Cap.one
  · exact PhaseCap.zero

theorem Graded.neg (h : Graded F) : Graded (-F) := by
  intro d; rw [map_neg]; exact (h d).neg

theorem Graded.add (h : Graded F) (h' : Graded G) : Graded (F+G) := by
  intro d; rw [map_add]; exact (h d).add (h' d)

theorem Graded.sum {ι : Type*} (s : Finset ι) (f : ι → First (A R))
    (h : ∀ i ∈ s, Graded (f i)) : Graded (∑ i ∈ s, f i) := by
  intro d; rw [map_sum]; exact PhaseCap.sum _ _ fun i hi => h i hi d

theorem Graded.mul (h : Graded F) (h' : Graded G) : Graded (F*G) := by
  intro d
  rw [coeff_mul]
  refine PhaseCap.sum _ _ fun i hi => ?_
  rw [← mem_antidiagonal.mp hi]
  exact (h _).mul (h' _)

variable {f g : Double (A R)}

theorem Valid.one : Valid (1 : Double (A R)) := by
  intro y; rw [coeff_one]
  split
  · exact Graded.one
  · exact Graded.zero

theorem Valid.X : Valid (PowerSeries.X : Double (A R)) := by
  intro y; rw [coeff_X]
  split
  · exact Graded.one
  · exact Graded.zero

theorem Valid.C (h : Graded F) : Valid (PowerSeries.C F) := by
  intro y; rw [coeff_C]
  split
  · exact h
  · exact Graded.zero

theorem Valid.add (h : Valid f) (h' : Valid g) : Valid (f+g) := by
  intro y; rw [map_add]; exact (h y).add (h' y)

theorem Valid.sub (h : Valid f) (h' : Valid g) : Valid (f-g) := by
  intro y; rw [map_sub, sub_eq_add_neg]; exact (h y).add (h' y).neg

theorem Valid.mul (h : Valid f) (h' : Valid g) : Valid (f*g) := by
  intro y
  rw [coeff_mul]
  exact Graded.sum _ _ fun i _ => (h i.1).mul (h' i.2)

theorem Valid.pow (h : Valid f) (k : ℕ) : Valid (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact Valid.one
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem Graded.rat [Algebra ℚ R] (q : ℚ) :
    Graded (algebraMap ℚ (First (A R)) q) := by
  have h : algebraMap ℚ (First (A R)) q =
      C (AddMonoidAlgebra.single 0 (C (C (algebraMap ℚ R q)))) := by
    rw [RingHom.map_rat_algebraMap (C : R →+* R⟦X⟧),
      RingHom.map_rat_algebraMap (C : R⟦X⟧ →+* A R), PowerSeries.algebraMap_apply]
    rfl
  intro d
  rw [h, coeff_C]
  split
  · exact PhaseCap.single _ (Cap.C (Upper.const _))
  · exact PhaseCap.zero

theorem Valid.log [Algebra ℚ R] (h : Valid f) (hc : constantCoeff f = 1) :
    Valid (logOf f) := by
  intro y
  have he := Axis.coeff_log_complement (1-f) (by simp [hc]) y
  rw [sub_sub_cancel] at he
  rw [he]
  exact Graded.sum _ _ fun k _ => (Graded.rat _).mul (((Valid.one.sub h).pow k) y)

end Explicit
end Turns.Reversal.ProjectionMoments.Pole
