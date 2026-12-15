import EvansScalar

/-! Sparse rational functions in the radius and frequency. All inverses
have explicit denominators. This is a representation of data, whose
geometric meaning is checked independently of their production. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Evans.Symbol

structure Piece where
  c : ℤ
  r : ℕ
  w : Fin 3

structure Fraction where
  den : Den
  num : List Piece

namespace Fraction
open Scalar

def evaluate (u v : Scalar) : List Piece → Scalar
  | [] => 0
  | t::a => int t.c * r ^ t.r * (![1,u,v] t.w) + evaluate u v a

def apply (f : Fraction) (u v : Scalar) := evaluate u v f.num * inv f.den
def expr (f : Fraction) := f.apply w (w^2)

def zero : Fraction := ⟨{},[]⟩
def one : Fraction := ⟨{},[⟨1,0,0⟩]⟩

def param (x u : ℝ) : List Piece → ℝ
  | [] => 0
  | t::a => (t.c:ℝ)*x^t.r * (![1,u,u^2] t.w) + param x u a

def val (f : Fraction) (x u : ℝ) :=
    let d := f.den
    param x u f.num * ((d.c:ℝ) * x^d.r * (5*x+7)^d.x * (5*x+26)^d.a *
      (125*x^2 + 350*x + 1176)^d.z)⁻¹

def radial (f : Fraction) : Prop := f.den.w = 0 ∧ f.den.v = 0
instance (f : Fraction) : Decidable f.radial := by unfold radial; infer_instance

theorem eval_eq {u v : Scalar} {p : Domain} (hv : v.val p = (u.val p)^2) (a : List Piece) :
    (evaluate u v a).val p = param p.r (u.val p) a := by
  induction a with
  | nil => simp [evaluate,param]
  | cons t a ih =>
    have h : (![1,u,v] t.w).val p = ![1,u.val p,(u.val p)^2] t.w := by
      generalize t.w = i
      fin_cases i <;> simp [hv]
    rw [evaluate,param,val_add,val_mul,val_mul,val_int,val_pow,val_r,h,ih]

theorem apply_eq (f : Fraction) (hf : f.radial)
    {u v : Scalar} {p : Domain} (hv : v.val p = (u.val p)^2) :
    (f.apply u v).val p = f.val p.r (u.val p) := by
  rw [apply,val_mul,eval_eq hv,val_inv]
  simp [Den.val,val,hf.1,hf.2]

theorem expr_eq (f : Fraction) (hf : f.radial) (p : Domain) :
    f.expr.val p = f.val p.r p.w :=
  f.apply_eq hf (val_pow _ _ _)

#print axioms apply_eq
#print axioms expr_eq
end Fraction
end PC3461.Evans.Symbol
