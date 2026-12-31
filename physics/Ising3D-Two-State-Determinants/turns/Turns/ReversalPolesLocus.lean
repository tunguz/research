import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# The eleven equations in the nonzero reversal chart

This is a direct solution of the equations of the smaller ideal in the
reduction section. The factorization of the last equation first splits
the chart according to the difference of two coordinates. It works over
every field of characteristic three and avoids a point-count argument.
-/

namespace Turns.Reversal

variable {K : Type*} [Field K]

/-- The eleven generators evaluated at an arbitrary point, in paper order. -/
def Eleven (a b e g h : K) : Prop :=
  g + b*h + b - e = 0 ∧
  e^2 + b*h - e*h + b = 0 ∧
  b*e - b*h + e*h - b - e = 0 ∧
  a*e - b*h - e*h - b - e = 0 ∧
  b^2 + b*h - e*h + e = 0 ∧
  a*b + b*h + b = 0 ∧
  e*h^2 - a^2 + a*h - b*h + e*h - b = 0 ∧
  b*h^2 - a^2 + a*h - b*h + e*h + b + e = 0 ∧
  a*h^2 - h^3 - a^2 + a*h - b*h + e*h - a - b + e + h = 0 ∧
  a^2*h - h^3 - a^2 + a*h - a + h = 0 ∧
  a^3 - h^3 - a + h = 0

/-- The coordinates that remain when r is normalized to one and d,i
are eliminated. Indices are those of the seven-row table. -/
def IsPoint (j : Fin 7) (a b e g h : K) : Prop :=
  match j with
  | 0 => a = 0 ∧ b = 0 ∧ e = 0 ∧ g = 0 ∧ h = 1
  | 1 => a = 0 ∧ b = 0 ∧ e = 0 ∧ g = 0 ∧ h = 2
  | 2 => a = 2 ∧ b = 0 ∧ e = 1 ∧ g = 1 ∧ h = 1
  | 3 => a = 0 ∧ b = 1 ∧ e = 0 ∧ g = 0 ∧ h = 2
  | 4 => a = 0 ∧ b = 2 ∧ e = 2 ∧ g = 2 ∧ h = 2
  | 5 => a = 2 ∧ b = 2 ∧ e = 2 ∧ g = 0 ∧ h = 0
  | 6 => a = 1 ∧ b = 2 ∧ e = 2 ∧ g = 1 ∧ h = 1

def LineOrPoint (a b e g h : K) : Prop :=
  (a = h ∧ b = 0 ∧ e = 0 ∧ g = 0) ∨ ∃ j : Fin 7, IsPoint j a b e g h

variable [CharP K 3] {a b e g h : K}

private theorem three : (3 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 3

private theorem neg_one_two : (-1 : K) = 2 := by
  linear_combination -(three (K := K))

private theorem delta_cases (q : a^3 - h^3 - a + h = 0) :
    a = h ∨ a = h+1 ∨ a = h-1 := by
  have p : (a-h) * ((a-(h+1)) * (a-(h-1))) = 0 := by
    linear_combination q + (a*h^2-a^2*h) * (three (K := K))
  simpa only [mul_eq_zero, sub_eq_zero] using p

/-- Every geometric zero belongs to the line or to the seven displayed
points. Only eight of the eleven relations are needed for this implication. -/
theorem eleven_locus (H : Eleven a b e g h) : LineOrPoint a b e g h := by
  obtain ⟨q1, _, q3, q4, q5, q6, q7, _, _, q10, q11⟩ := H
  have h3 := three (K := K)
  have h2 := neg_one_two (K := K)
  rcases delta_cases q11 with rfl | rfl | rfl
  · have he : e = -b * (a+1) := by linear_combination -q4
    have hb : b * (a-1) = 0 := by linear_combination -q6 + a*b*h3
    rcases mul_eq_zero.mp hb with rfl | ha
    · left
      simp only [neg_zero, zero_mul] at he
      subst e
      exact ⟨rfl, rfl, rfl, by simpa using q1⟩
    have ha' := sub_eq_zero.mp ha
    subst a
    have hb' : b * (b+1) = 0 := by linear_combination q5
    rcases mul_eq_zero.mp hb' with rfl | hb''
    · left
      simp only [neg_zero, zero_mul] at he
      subst e
      exact ⟨rfl, rfl, rfl, by simpa using q1⟩
    have hb : b = -1 := by linear_combination hb''
    subst b
    right
    refine ⟨6, rfl, h2, ?_, ?_, rfl⟩
    · linear_combination he
    · linear_combination q1 + he + h3
  · have hh : (h-1)*(h+1) = 0 := by
      linear_combination -q10 + (h^2-1)*h3
    rcases mul_eq_zero.mp hh with hh | hh
    · have hh' := sub_eq_zero.mp hh
      subst h
      have hb : b = 0 := by linear_combination q6 - b*h3
      subst b
      have he : e = 1 := by linear_combination -q7 + (e-1)*h3
      right
      exact ⟨2, by norm_num, rfl, he, by linear_combination q1 + he, rfl⟩
    have hh' : h = -1 := by linear_combination hh
    subst h
    have he : e = b^2 - b := by linear_combination -q5 + e*h3
    have hg : g = e := by linear_combination q1
    have hb : b * ((b-1)*(b+1)) = 0 := by
      linear_combination q3 - (b+1)*he + e*h3
    right
    simp only [mul_eq_zero] at hb
    rcases hb with rfl | hb | hb
    · exact ⟨1, by ring, rfl, by linear_combination he, by linear_combination hg + he, h2⟩
    · have hb' := sub_eq_zero.mp hb
      subst b
      exact ⟨3, by ring, rfl, by linear_combination he, by linear_combination hg + he, h2⟩
    have hb' : b = -1 := by linear_combination hb
    subst b
    exact ⟨4, by ring, h2, by linear_combination he, by linear_combination hg + he, h2⟩
  · have hh : h*(h-1) = 0 := by
      linear_combination q10 + (h*(h-1))*h3
    right
    rcases mul_eq_zero.mp hh with rfl | hh
    · have hb : b = -1 := by linear_combination -q7
      subst b
      have he : e = -1 := by linear_combination q4 + e*h3
      exact ⟨5, by simpa using h2, h2, he.trans h2, by linear_combination q1 + he, rfl⟩
    have hh' := sub_eq_zero.mp hh
    subst h
    have hb : b = 0 := by linear_combination -q6 + b*h3
    subst b
    have he : e = 0 := by linear_combination q4 + e*h3
    exact ⟨0, by ring, rfl, he, by linear_combination q1 + he, rfl⟩

theorem eleven_of_point {j : Fin 7} (hp : IsPoint j a b e g h) : Eleven a b e g h := by
  fin_cases j <;> simp only [IsPoint] at hp <;>
    rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    unfold Eleven <;> reduce_mod_char! <;> simp

theorem eleven_iff : Eleven a b e g h ↔ LineOrPoint a b e g h := by
  refine ⟨eleven_locus, ?_⟩
  rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨j,hj⟩)
  · simp [Eleven, sq]
    constructor <;> ring
  · exact eleven_of_point hj

end Turns.Reversal
