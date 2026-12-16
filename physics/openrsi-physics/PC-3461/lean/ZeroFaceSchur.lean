import ZeroConeSchur

/- In zero_faces.cpp both quadratic forms have a separate sixth
coordinate. The sixth row of the growth matrix only couples this
coordinate to the third one. Eliminate the sixth variable first. -/
set_option autoImplicit false
namespace PC3461.Projection.Zero.Face
open Cone

def check6 (a b c d e f g h i j k l m n o p q : ℤ) : Bool :=
  decide (0 < p) && check5
    (p*a) (p*b) (p*c) (p*d) (p*e) (p*f) (p*g) (p*h) (p*i)
    (p*j - q*q) (p*k) (p*l) (p*m) (p*n) (p*o)

noncomputable def q6 (a b c d e f g h i j k l m n o p q x y z s r w : ℝ) : ℝ :=
  q5 a b c d e f g h i j k l m n o x y z s r + p*w^2 + 2*q*w*z

def Nonzero (x y z s r w : ℝ) : Prop :=
  ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ s = 0 ∧ r = 0 ∧ w = 0)

theorem sound6 {a b c d e f g h i j k l m n o p q : ℤ}
    (ok : check6 a b c d e f g h i j k l m n o p q = true)
    (x y z s r w : ℝ) (nz : Nonzero x y z s r w) :
    0 < q6 a b c d e f g h i j k l m n o p q x y z s r w := by
  simp only [check6, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hp : 0 < (p : ℝ) := by exact_mod_cast ok.1
  by_cases ht : x = 0 ∧ y = 0 ∧ z = 0 ∧ s = 0 ∧ r = 0
  · rcases ht with ⟨rfl,rfl,rfl,rfl,rfl⟩
    simp [Nonzero] at nz
    simpa [q1,q2,q3,q4,q5,q6] using mul_pos hp (sq_pos_of_ne_zero nz)
  have hq := sound5 ok.2 x y z s r ht
  push_cast at hq
  apply pos_of_mul_pos_right _ hp.le
  have sq := sq_nonneg ((p : ℝ)*w + q*z)
  convert add_pos_of_nonneg_of_pos sq hq using 1
  simp only [q1,q2,q3,q4,q5,q6]
  ring

#print axioms sound6
end PC3461.Projection.Zero.Face
