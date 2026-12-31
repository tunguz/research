import Turns.ReversalRepeatDegreeValid
import Turns.AxisLog
import Mathlib.RingTheory.PowerSeries.Exp

/-! # Closure of the repeated-root bounds under logarithms and exponentiation -/
noncomputable section
namespace Turns.RepeatDegree
open Axis PowerSeries

variable {R : Type*} [CommRing R]

/-- A multiplicative family of coefficient tests on a formal series. -/
structure Tests (R : Type*) [CommRing R] where
  good : ℕ → R → Prop
  zero : ∀ {m}, good m 0
  one : good 0 1
  add : ∀ {m f g}, good m f → good m g → good m (f+g)
  neg : ∀ {m f}, good m f → good m (-f)
  mul : ∀ {m n f g}, good m f → good n g → good (m+n) (f*g)

namespace Tests
variable {T : Tests R} {m n : ℕ} {f g : R⟦X⟧}

def ok (T : Tests R) (p : R⟦X⟧) : Prop := ∀ k, T.good k (coeff k p)

theorem sum {ι : Type*} (t : Finset ι) (p : ι → R) (h : ∀ i ∈ t, T.good m (p i)) :
    T.good m (∑ i ∈ t, p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact T.zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact T.add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ok.one : T.ok 1 := by
  intro n
  rw [coeff_one]
  split
  · subst n; exact T.one
  · exact T.zero

theorem ok.add (h : T.ok f) (h' : T.ok g) : T.ok (f+g) := by
  intro n
  rw [map_add]; exact T.add (h n) (h' n)

theorem ok.neg (h : T.ok f) : T.ok (-f) := by
  intro n
  rw [map_neg]; exact T.neg (h n)

theorem ok.sub (h : T.ok f) (h' : T.ok g) : T.ok (f-g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem ok.mul (h : T.ok f) (h' : T.ok g) : T.ok (f*g) := by
  intro k
  rw [coeff_mul]
  apply sum
  intro a ha
  rw [Finset.mem_antidiagonal] at ha
  rw [← ha]
  exact T.mul (h _) (h' _)

theorem ok.pow (h : T.ok f) (n : ℕ) : T.ok (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ok.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem ok.term {x : R} (h : T.good n x) : T.ok (C x * X^n) := by
  intro k
  rw [coeff_C_mul_X_pow]
  split
  · subst k; exact h
  · exact T.zero

variable [Algebra ℚ R]

theorem ok.log (h : T.ok f) (hf : constantCoeff f = 1)
    (hc : ∀ q : ℚ, T.good 0 (algebraMap ℚ R q)) : T.ok (logOf f) := by
  intro n
  have he := coeff_log_complement (1-f) (by simp [hf]) n
  rw [sub_sub_cancel] at he
  rw [he]
  refine sum _ _ fun m _ => ?_
  have hq := T.mul (hc (-1 / (m : ℚ))) ((((ok.one (T := T)).sub h).pow m) n)
  rwa [zero_add] at hq

theorem ok.exp (h : T.ok f) (hf : constantCoeff f = 0)
    (hc : ∀ q : ℚ, T.good 0 (algebraMap ℚ R q)) : T.ok ((PowerSeries.exp R).subst f) := by
  intro n
  have has := HasSubst.of_constantCoeff_zero' hf
  have hs := coeff_subst_finite' has (PowerSeries.exp R) n
  classical
  rw [coeff_subst' has, finsum_eq_sum_of_support_subset _ (s := hs.toFinset)
    (fun d hd => hs.mem_toFinset.mpr hd)]
  refine sum _ _ fun m _ => ?_
  rw [smul_eq_mul, coeff_exp]
  have hq := T.mul (hc (1 / m.factorial : ℚ)) ((h.pow m) n)
  rwa [zero_add] at hq

end Tests

def validTest (s : Bool) : Tests (Three R) where
  good := Valid s
  zero := .zero
  one := .one
  add := .add
  neg := .neg
  mul := .mul

/-- The one-index bound after all Laurent projections. -/
def Projected (s : Bool) (m : ℕ) (p : R⟦X⟧) : Prop :=
  Upper (2*m) p ∧ (s = true → 0 < m → coeff (2*m) p = 0)

theorem Valid.projected {s : Bool} {m : ℕ} {p : Three R} (h : Valid s m p) :
    Projected s m (ct3 p) :=
  ⟨h.ct, fun hs hm => by subst s; exact h.ct_strict hm⟩

theorem Projected.mul {s : Bool} {m n : ℕ} {p q : R⟦X⟧}
    (h : Projected s m p) (h' : Projected s n q) : Projected s (m+n) (p*q) := by
  constructor
  · rw [mul_add]; exact h.1.mul h'.1
  intro hs hl
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_antidiagonal] at ha
  rcases lt_trichotomy a.1 (2*m) with h₁ | h₁ | h₁
  · rw [h'.1 _ (by omega), mul_zero]
  · by_cases hm : 0 < m
    · rw [h₁, h.2 hs hm, zero_mul]
    · rw [show a.2 = 2*n by omega, h'.2 hs (by omega), mul_zero]
  · rw [h.1 _ h₁, zero_mul]

def projectTest (s : Bool) : Tests R⟦X⟧ where
  good := Projected s
  zero := ⟨Upper.zero, fun _ _ => map_zero _⟩
  one := ⟨Upper.one, fun _ h => by omega⟩
  add := fun h h' => ⟨h.1.add h'.1, fun he hm => by rw [map_add, h.2 he hm, h'.2 he hm, add_zero]⟩
  neg := fun h => ⟨h.1.neg, fun he hm => by rw [map_neg, h.2 he hm, neg_zero]⟩
  mul := Projected.mul

def projectSeries (p : (Three R)⟦X⟧) : R⟦X⟧⟦X⟧ := mk fun m => ct3 (coeff m p)

theorem projectSeries_ok {s : Bool} {p : (Three R)⟦X⟧} (h : (validTest s).ok p) :
    (projectTest s).ok (projectSeries p) := by
  intro n
  rw [projectSeries, coeff_mk]
  exact Valid.projected (h n)

variable [Algebra ℚ R]

theorem log_ok {s : Bool} {p : (Three R)⟦X⟧} (h : (validTest s).ok p)
    (hp : constantCoeff p = 1) : (projectTest s).ok (projectSeries (logOf p)) := by
  apply projectSeries_ok
  apply h.log hp
  intro q
  have hq := Valid.const (s := s) (algebraMap ℚ R q)
  simp only [scalar, RingHom.comp_apply] at hq
  simp only [PowerSeries.algebraMap_apply, LaurentPolynomial.algebraMap_apply]
  exact hq

def normSeries (p : (Three R)⟦X⟧) : R⟦X⟧⟦X⟧ :=
  (PowerSeries.exp R⟦X⟧).subst (projectSeries (logOf p))

omit [Algebra ℚ R] in
private theorem projectSeries_zero {p : (Three R)⟦X⟧} (h : constantCoeff p = 0) :
    constantCoeff (projectSeries p) = 0 := by
  have h₁ : coeff 0 p = 0 := (coeff_zero_eq_constantCoeff_apply p).trans h
  rw [← coeff_zero_eq_constantCoeff_apply, projectSeries, coeff_mk, h₁]
  ext1 n
  simp [ct3, projectAxis, ctCoeff]

set_option maxHeartbeats 700000 in
theorem norm_ok {s : Bool} {p : (Three R)⟦X⟧} (h : (validTest s).ok p)
    (hp : constantCoeff p = 1) : (projectTest s).ok (normSeries p) := by
  apply (log_ok h hp).exp
  · exact projectSeries_zero (p := logOf p) (constantCoeff_logOf (f := p) hp)
  · intro q
    rw [PowerSeries.algebraMap_apply]
    exact ⟨Upper.const _, fun _ h => by omega⟩

end Turns.RepeatDegree
