import EvansRational
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Derivatives along arbitrary curves of radius and latitude. The bounds
on the chart are used only to justify inversions. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace PC3461.Evans.Symbol

def Partial (f u v : Scalar) : Prop :=
  ∀ (γ : ℝ → Domain) (t a b : ℝ),
    HasDerivAt (fun x => (γ x).r) a t → HasDerivAt (fun x => (γ x).m) b t →
    HasDerivAt (fun x => f.val (γ x)) (a*u.val (γ t)+b*v.val (γ t)) t

theorem Partial.constant {f : Scalar} {c : ℝ} (h : ∀ p, f.val p = c) :
    Partial f 0 0 := by
  intro γ t a b _ _
  simp only [h, Scalar.val_zero, mul_zero, add_zero]
  exact hasDerivAt_const _ _

theorem Partial.add {f g u v x y : Scalar} (h : Partial f u v) (k : Partial g x y) :
    Partial (f+g) (u+x) (v+y) := by
  intro γ t a b ha hb
  simp only [Scalar.val_add]
  apply ((h γ t a b ha hb).add (k γ t a b ha hb)).congr_deriv
  ring

theorem Partial.mul {f g u v x y : Scalar} (h : Partial f u v) (k : Partial g x y) :
    Partial (f*g) (u*g+f*x) (v*g+f*y) := by
  intro γ t a b ha hb
  simp only [Scalar.val_add,Scalar.val_mul]
  apply ((h γ t a b ha hb).mul (k γ t a b ha hb)).congr_deriv
  ring

theorem Partial.neg {f u v : Scalar} (h : Partial f u v) : Partial (-f) (-u) (-v) := by
  intro γ t a b ha hb
  simp only [Scalar.val_neg]
  apply (h γ t a b ha hb).neg.congr_deriv
  ring

theorem Partial.inv {f u v g : Scalar} (h : Partial f u v)
    (he : ∀ p, f.val p * g.val p = 1) :
    Partial g (-(u*g*g)) (-(v*g*g)) := by
  intro γ t a b ha hb
  have hn (p) : f.val p ≠ 0 := left_ne_zero_of_mul_eq_one (he p)
  have hg (p) : g.val p = (f.val p)⁻¹ := by
    apply mul_left_cancel₀ (hn p)
    rw [he,mul_inv_cancel₀ (hn p)]
  simp only [Scalar.val_neg,Scalar.val_mul,hg]
  apply ((h γ t a b ha hb).inv (hn _)).congr_deriv
  simp only [div_eq_mul_inv]; ring

structure Function2 where
  v : Scalar
  dr : Scalar
  dm : Scalar
  drr : Scalar
  drm : Scalar
  dmm : Scalar
  h : Partial v dr dm
  hr : Partial dr drr drm
  hm : Partial dm drm dmm

namespace Function2

def const (x : Scalar) (h : Partial x 0 0) : Function2 :=
  ⟨x,0,0,0,0,0,h,.constant Scalar.val_zero,.constant Scalar.val_zero⟩

def rat (i : ℤ) (j : ℕ) := const (Scalar.rat i j) (.constant (Scalar.val_rat i j))
instance (n : ℕ) : OfNat Function2 n :=
  ⟨const (OfNat.ofNat n) (.constant (Scalar.val_nat n))⟩

def r : Function2 := ⟨Scalar.r,1,0,0,0,0,by
  intro γ t a b ha _
  simpa using ha, .constant Scalar.val_one,.constant Scalar.val_zero⟩

def m : Function2 := ⟨Scalar.m,0,1,0,0,0,by
  intro γ t a b _ hb
  simpa using hb, .constant Scalar.val_zero,.constant Scalar.val_one⟩

instance : Add Function2 := ⟨fun x y =>
  ⟨x.v+y.v,x.dr+y.dr,x.dm+y.dm,x.drr+y.drr,x.drm+y.drm,x.dmm+y.dmm,
    x.h.add y.h,x.hr.add y.hr,x.hm.add y.hm⟩⟩
instance : Neg Function2 := ⟨fun x =>
  ⟨-x.v,-x.dr,-x.dm,-x.drr,-x.drm,-x.dmm,x.h.neg,x.hr.neg,x.hm.neg⟩⟩
instance : Sub Function2 := ⟨fun x y => x + (-y)⟩

theorem Partial.congr {f u v u' v' : Scalar} (h : Partial f u v)
    (hx : ∀ p, u.val p = u'.val p) (hy : ∀ p, v.val p = v'.val p) :
    Partial f u' v' := by
  intro γ t a b ha hb
  rw [← hx,← hy]
  exact h γ t a b ha hb

instance : Mul Function2 := ⟨fun x y =>
  ⟨x.v*y.v,x.dr*y.v+x.v*y.dr,x.dm*y.v+x.v*y.dm,
    x.drr*y.v+x.dr*y.dr+(x.dr*y.dr+x.v*y.drr),
    x.drm*y.v+x.dr*y.dm+(x.dm*y.dr+x.v*y.drm),
    x.dmm*y.v+x.dm*y.dm+(x.dm*y.dm+x.v*y.dmm),
    x.h.mul y.h,(x.hr.mul y.h).add (x.h.mul y.hr),
    Partial.congr ((x.hm.mul y.h).add (x.h.mul y.hm))
      (by intro p; simp; ring) (by intro p; rfl)⟩⟩

def pow (x : Function2) : ℕ → Function2
  | 0 => 1
  | n+1 => pow x n * x

instance : Pow Function2 ℕ := ⟨pow⟩

def invert (x : Function2) (d : Den) (he : ∀ p, x.v.val p = d.val p) : Function2 :=
  let g := Scalar.inv d
  have hg : Partial g (-(x.dr*g*g)) (-(x.dm*g*g)) :=
    x.h.inv (fun p => by rw [he]; exact mul_inv_cancel₀ (d.pos p).ne')
  ⟨g,-(x.dr*g*g),-(x.dm*g*g),
    -(x.drr*g*g)+2*x.dr*x.dr*g^3, -(x.drm*g*g)+2*x.dr*x.dm*g^3,
    -(x.dmm*g*g)+2*x.dm*x.dm*g^3,hg,
    Partial.congr ((x.hr.mul hg).mul hg).neg
      (by intro p; simp only [Scalar.val_mul,Scalar.val_neg,Scalar.val_add,Scalar.val_pow,
        Scalar.val_nat 2]; norm_num; ring)
      (by intro p; simp only [Scalar.val_mul,Scalar.val_neg,Scalar.val_add,Scalar.val_pow,
        Scalar.val_nat 2]; norm_num; ring),
    Partial.congr ((x.hm.mul hg).mul hg).neg
      (by intro p; simp only [Scalar.val_mul,Scalar.val_neg,Scalar.val_add,Scalar.val_pow,
        Scalar.val_nat 2]; norm_num; ring)
      (by intro p; simp only [Scalar.val_mul,Scalar.val_neg,Scalar.val_add,Scalar.val_pow,
        Scalar.val_nat 2]; norm_num; ring)⟩

@[simp] theorem v_r : r.v = Scalar.r := rfl
@[simp] theorem v_m : m.v = Scalar.m := rfl
@[simp] theorem v_rat (a : ℤ) (b : ℕ) : (rat a b).v = Scalar.rat a b := rfl
@[simp] theorem v_nat (n : ℕ) : (OfNat.ofNat n : Function2).v = (OfNat.ofNat n : Scalar) := rfl
@[simp] theorem v_zero : (0:Function2).v = 0 := rfl
@[simp] theorem v_one : (1:Function2).v = 1 := rfl
@[simp] theorem v_add (x y : Function2) : (x+y).v = x.v+y.v := rfl
@[simp] theorem v_mul (x y : Function2) : (x*y).v = x.v*y.v := rfl
@[simp] theorem v_neg (x : Function2) : (-x).v = -x.v := rfl
@[simp] theorem v_sub (x y : Function2) : (x-y).v = x.v-y.v := rfl
@[simp] theorem v_pow (x : Function2) (n : ℕ) : (x^n).v = x.v^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (x^n * x).v = x.v^n * x.v
    rw [v_mul,ih]

def ir := invert r {r := 1} (by intro p; simp [Den.val])
def ix := invert (5*r+7) {x := 1} (by intro p; norm_num [Den.val,v_nat 5,v_nat 7,v_nat 26,v_nat 125,v_nat 350,v_nat 1176,Scalar.val_nat 5,Scalar.val_nat 7,Scalar.val_nat 26,Scalar.val_nat 125,Scalar.val_nat 350,Scalar.val_nat 1176])
def ia := invert (5*r+26) {a := 1} (by intro p; norm_num [Den.val,v_nat 5,v_nat 7,v_nat 26,v_nat 125,v_nat 350,v_nat 1176,Scalar.val_nat 5,Scalar.val_nat 7,Scalar.val_nat 26,Scalar.val_nat 125,Scalar.val_nat 350,Scalar.val_nat 1176])
def iz := invert (125*r^2+350*r+1176) {z := 1} (by intro p; norm_num [Den.val,v_nat 5,v_nat 7,v_nat 26,v_nat 125,v_nat 350,v_nat 1176,Scalar.val_nat 5,Scalar.val_nat 7,Scalar.val_nat 26,Scalar.val_nat 125,Scalar.val_nat 350,Scalar.val_nat 1176])
def iv := invert (1-m^2) {v := 1} (by intro p; simp [Den.val])

@[simp] theorem v_ir : ir.v = Scalar.inv {r := 1} := rfl
@[simp] theorem v_ix : ix.v = Scalar.inv {x := 1} := rfl
@[simp] theorem v_ia : ia.v = Scalar.inv {a := 1} := rfl
@[simp] theorem v_iz : iz.v = Scalar.inv {z := 1} := rfl
@[simp] theorem v_iv : iv.v = Scalar.inv {v := 1} := rfl

#print axioms invert
#print axioms v_pow
end Function2
end PC3461.Evans.Symbol
