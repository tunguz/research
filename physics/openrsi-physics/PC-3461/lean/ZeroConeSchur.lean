import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/- Fraction-free symmetric elimination for the five coordinates of
zero_slope_cone.md. Each row of arguments lists the upper triangle.
The recursion never divides and only compares integers. -/
set_option autoImplicit false
namespace PC3461.Projection.Zero.Cone

def check1 (a : ℤ) : Bool :=
  decide (0 < a)

noncomputable def q1 (a x : ℝ) : ℝ :=
  a*x^2

theorem sound1 {a : ℤ} (ok : check1 a = true)
    (x : ℝ) (nz : ¬ (x = 0)) : 0 < q1 a x := by
  simp only [check1, decide_eq_true_eq] at ok
  exact mul_pos (by exact_mod_cast ok) (sq_pos_of_ne_zero nz)

def check2 (a b c : ℤ) : Bool :=
  decide (0 < a) &&
    check1 (a*c - b*b)

noncomputable def q2 (a b c x y : ℝ) : ℝ :=
  a*x^2 + 2*x*(b*y) + q1 c y

theorem sound2 {a b c : ℤ} (ok : check2 a b c = true)
    (x y : ℝ) (nz : ¬ (x = 0 ∧ y = 0)) : 0 < q2 a b c x y := by
  simp only [check2, Bool.and_eq_true, decide_eq_true_eq] at ok
  have ha : 0 < (a : ℝ) := by exact_mod_cast ok.1
  by_cases ht : y = 0
  · rcases ht with rfl
    simp at nz
    simpa [q1, q2] using mul_pos ha (sq_pos_of_ne_zero nz)
  have hq := sound1 ok.2 y ht
  push_cast at hq
  apply pos_of_mul_pos_right _ ha.le
  have sq := sq_nonneg ((a : ℝ)*x + b*y)
  convert add_pos_of_nonneg_of_pos sq hq using 1
  simp only [q1, q2]
  ring

def check3 (a b c d e f : ℤ) : Bool :=
  decide (0 < a) &&
    check2 (a*d - b*b) (a*e - b*c) (a*f - c*c)

noncomputable def q3 (a b c d e f x y z : ℝ) : ℝ :=
  a*x^2 + 2*x*(b*y + c*z) + q2 d e f y z

theorem sound3 {a b c d e f : ℤ} (ok : check3 a b c d e f = true)
    (x y z : ℝ) (nz : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) : 0 < q3 a b c d e f x y z := by
  simp only [check3, Bool.and_eq_true, decide_eq_true_eq] at ok
  have ha : 0 < (a : ℝ) := by exact_mod_cast ok.1
  by_cases ht : y = 0 ∧ z = 0
  · rcases ht with ⟨rfl, rfl⟩
    simp at nz
    simpa [q1, q2, q3] using mul_pos ha (sq_pos_of_ne_zero nz)
  have hq := sound2 ok.2 y z ht
  push_cast at hq
  apply pos_of_mul_pos_right _ ha.le
  have sq := sq_nonneg ((a : ℝ)*x + b*y + c*z)
  convert add_pos_of_nonneg_of_pos sq hq using 1
  simp only [q1, q2, q3]
  ring

def check4 (a b c d e f g h i j : ℤ) : Bool :=
  decide (0 < a) &&
    check3 (a*e - b*b) (a*f - b*c) (a*g - b*d) (a*h - c*c) (a*i - c*d) (a*j - d*d)

noncomputable def q4 (a b c d e f g h i j x y z u : ℝ) : ℝ :=
  a*x^2 + 2*x*(b*y + c*z + d*u) + q3 e f g h i j y z u

theorem sound4 {a b c d e f g h i j : ℤ} (ok : check4 a b c d e f g h i j = true)
    (x y z u : ℝ) (nz : ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ u = 0)) : 0 < q4 a b c d e f g h i j x y z u := by
  simp only [check4, Bool.and_eq_true, decide_eq_true_eq] at ok
  have ha : 0 < (a : ℝ) := by exact_mod_cast ok.1
  by_cases ht : y = 0 ∧ z = 0 ∧ u = 0
  · rcases ht with ⟨rfl, rfl, rfl⟩
    simp at nz
    simpa [q1, q2, q3, q4] using mul_pos ha (sq_pos_of_ne_zero nz)
  have hq := sound3 ok.2 y z u ht
  push_cast at hq
  apply pos_of_mul_pos_right _ ha.le
  have sq := sq_nonneg ((a : ℝ)*x + b*y + c*z + d*u)
  convert add_pos_of_nonneg_of_pos sq hq using 1
  simp only [q1, q2, q3, q4]
  ring

def check5 (a b c d e f g h i j k l m n o : ℤ) : Bool :=
  decide (0 < a) &&
    check4 (a*f - b*b) (a*g - b*c) (a*h - b*d) (a*i - b*e) (a*j - c*c) (a*k - c*d) (a*l - c*e) (a*m - d*d) (a*n - d*e) (a*o - e*e)

noncomputable def q5 (a b c d e f g h i j k l m n o x y z u w : ℝ) : ℝ :=
  a*x^2 + 2*x*(b*y + c*z + d*u + e*w) + q4 f g h i j k l m n o y z u w

theorem sound5 {a b c d e f g h i j k l m n o : ℤ} (ok : check5 a b c d e f g h i j k l m n o = true)
    (x y z u w : ℝ) (nz : ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ u = 0 ∧ w = 0)) : 0 < q5 a b c d e f g h i j k l m n o x y z u w := by
  simp only [check5, Bool.and_eq_true, decide_eq_true_eq] at ok
  have ha : 0 < (a : ℝ) := by exact_mod_cast ok.1
  by_cases ht : y = 0 ∧ z = 0 ∧ u = 0 ∧ w = 0
  · rcases ht with ⟨rfl, rfl, rfl, rfl⟩
    simp at nz
    simpa [q1, q2, q3, q4, q5] using mul_pos ha (sq_pos_of_ne_zero nz)
  have hq := sound4 ok.2 y z u w ht
  push_cast at hq
  apply pos_of_mul_pos_right _ ha.le
  have sq := sq_nonneg ((a : ℝ)*x + b*y + c*z + d*u + e*w)
  convert add_pos_of_nonneg_of_pos sq hq using 1
  simp only [q1, q2, q3, q4, q5]
  ring

#print axioms sound5
end PC3461.Projection.Zero.Cone
