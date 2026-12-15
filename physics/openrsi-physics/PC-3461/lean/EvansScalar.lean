import EvansFactors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-! Proof-carrying scalar expressions. The rational function and the
integer used to test its numerator are evaluated by separate maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PC3461.Evans.Symbol

structure Frac where
  n : Word
  d : Den

namespace Frac

def constant (i : ℤ) : Frac := ⟨Word.int i,{}⟩
def clean (l : Layout) (x : Frac) : Frac :=
  if x.n.test l then constant 0 else x
def plus (l : Layout) (x y : Frac) : Frac :=
  clean l ⟨(x.n.times ((x.d.left y.d).word l)).plus (y.n.times ((x.d.right y.d).word l)),
    x.d.join y.d⟩
def times (l : Layout) (x y : Frac) : Frac :=
  clean l ⟨x.n.times y.n,x.d.mul y.d⟩
def minus (x : Frac) : Frac := ⟨(Word.int (-1)).times x.n,x.d⟩

def Valid (l : Layout) (p : Domain) (x : Frac) (a : ℝ) : Prop :=
  Word.Valid l p.toPoint x.n (a * x.d.val p)

variable {l : Layout} {p : Domain} {x y : Frac} {a b : ℝ}

theorem valid_const (l : Layout) (p : Domain) (i : ℤ) : Valid l p (constant i) (i:ℝ) := by
  simpa [Valid,constant,Den.val] using Word.valid_int l p.toPoint i

theorem Valid.zero (h : Valid l p x a) (ht : x.n.test l = true) : a = 0 :=
  (mul_eq_zero.mp (Word.Valid.zero h ht)).resolve_right (x.d.pos p).ne'

theorem Valid.clean (h : Valid l p x a) : Valid l p (Frac.clean l x) a := by
  rw [Frac.clean]
  split
  next he => rw [h.zero he]; simpa using valid_const l p 0
  exact h

theorem Valid.plus (hx : Valid l p x a) (hy : Valid l p y b) :
    Valid l p (Frac.plus l x y) (a+b) := by
  apply Valid.clean
  have h := (Word.Valid.times hx ((x.d.left y.d).valid l p)).plus
    (Word.Valid.times hy ((x.d.right y.d).valid l p))
  rw [mul_assoc, mul_assoc b, ← Den.mul_val, ← Den.mul_val, Den.left_eq, Den.right_eq,
    ← add_mul] at h
  exact h

theorem Valid.times (hx : Valid l p x a) (hy : Valid l p y b) :
    Valid l p (Frac.times l x y) (a*b) := by
  apply Valid.clean
  have h := Word.Valid.times hx hy
  rw [mul_mul_mul_comm, ← Den.mul_val] at h
  exact h

theorem Valid.minus (hx : Valid l p x a) : Valid l p x.minus (-a) := by
  have h := (Word.valid_int l p.toPoint (-1)).times hx
  rw [Int.cast_neg, Int.cast_one,neg_one_mul, ← neg_mul] at h
  exact h

end Frac

structure Scalar where
  val : Domain → ℝ
  code : Layout → Frac
  valid : ∀ l p, Frac.Valid l p (code l) (val p)

noncomputable section
namespace Scalar

def int (i : ℤ) : Scalar :=
  ⟨fun _ => i,fun _ => Frac.constant i,fun l p => Frac.valid_const l p i⟩

instance (n : ℕ) : OfNat Scalar n := ⟨int n⟩
instance : Add Scalar := ⟨fun u v => ⟨fun p => u.val p + v.val p,
  fun l => Frac.plus l (u.code l) (v.code l),
  fun l p => (u.valid l p).plus (v.valid l p)⟩⟩
instance : Mul Scalar := ⟨fun u v => ⟨fun p => u.val p * v.val p,
  fun l => Frac.times l (u.code l) (v.code l),
  fun l p => (u.valid l p).times (v.valid l p)⟩⟩
instance : Neg Scalar := ⟨fun u => ⟨fun p => -u.val p,fun l => (u.code l).minus,
  fun l p => (u.valid l p).minus⟩⟩
instance : Sub Scalar := ⟨fun u v => u + (-v)⟩

def pow (x : Scalar) : ℕ → Scalar
  | 0 => 1
  | n+1 => pow x n * x
instance : Pow Scalar ℕ := ⟨pow⟩

def inv (d : Den) : Scalar := ⟨fun p => (d.val p)⁻¹,fun _ => ⟨Word.int 1,d⟩,by
  intro l p
  change Word.Valid l p.toPoint (Word.int 1) ((d.val p)⁻¹ * d.val p)
  rw [inv_mul_cancel₀ (d.pos p).ne']
  simpa using Word.valid_int l p.toPoint 1⟩

def unitFrac (c : ℕ) : Scalar := if h : 0 < c then inv { c, hc := h } else 0
def rat (n : ℤ) (d : ℕ) : Scalar := int n * unitFrac d

def r : Scalar := ⟨fun p => p.r, fun l => ⟨Den.wr l,{}⟩,
  fun l p => by simpa [Frac.Valid,Den.val] using Den.valid_r l p⟩
def w : Scalar := ⟨fun p => p.w, fun l => ⟨Den.ww l,{}⟩,
  fun l p => by simpa [Frac.Valid,Den.val] using Den.valid_w l p⟩
def m : Scalar := ⟨fun p => p.m, fun l => ⟨Den.wm l,{}⟩,
  fun l p => by simpa [Frac.Valid,Den.val] using Den.valid_m l p⟩

def sum : {n : ℕ} → (Fin n → Scalar) → Scalar
  | 0, _ => 0
  | n+1, f => f 0 + sum (fun i : Fin n => f i.succ)

def test (l : Layout) (x : Scalar) := (x.code l).n.test l
def equal (l : Layout) (x y : Scalar) := test l (x-y)

theorem sound {x : Scalar} {l : Layout} (ht : x.test l = true) (p : Domain) :
    x.val p = 0 := (x.valid l p).zero ht

theorem sound_eq {x y : Scalar} {l : Layout} (ht : equal l x y = true) (p : Domain) :
    x.val p = y.val p := sub_eq_zero.mp (sound (x := x-y) ht p)

@[simp] theorem val_int (i : ℤ) (p : Domain) : (int i).val p = i := rfl
@[simp] theorem val_nat (i : ℕ) (p : Domain) :
    (OfNat.ofNat i : Scalar).val p = (i:ℝ) := Int.cast_natCast _
@[simp] theorem val_zero (p : Domain) : (0:Scalar).val p = 0 := by
  change ((0:ℤ):ℝ) = 0
  norm_num
@[simp] theorem val_one (p : Domain) : (1:Scalar).val p = 1 := by
  change ((1:ℤ):ℝ) = 1
  norm_num
@[simp] theorem val_neg (x : Scalar) (p : Domain) : (-x).val p = -x.val p := rfl
@[simp] theorem val_add (x y : Scalar) (p : Domain) : (x+y).val p = x.val p + y.val p := rfl
@[simp] theorem val_mul (x y : Scalar) (p : Domain) : (x*y).val p = x.val p * y.val p := rfl
@[simp] theorem val_sub (x y : Scalar) (p : Domain) : (x-y).val p = x.val p - y.val p :=
  (sub_eq_add_neg _ _).symm
@[simp] theorem val_pow (x : Scalar) (p : Domain) (n : ℕ) :
    (x^n).val p = x.val p ^ n := by
  change (pow x n).val p = _
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow,val_mul,ih,pow_succ]

@[simp] theorem val_inv (d : Den) (p : Domain) : (inv d).val p = (d.val p)⁻¹ := rfl

@[simp] theorem val_unitFrac (c : ℕ) (p : Domain) :
    (unitFrac c).val p = (c:ℝ)⁻¹ := by
  rw [unitFrac]
  split
  · simp [Den.val]
  next h => simp [Nat.eq_zero_of_not_pos h]

@[simp] theorem val_rat (i : ℤ) (c : ℕ) (p : Domain) :
    (rat i c).val p = (i:ℝ)/c := by simp [rat,div_eq_mul_inv]
@[simp] theorem val_r (p : Domain) : r.val p = p.r := rfl
@[simp] theorem val_m (p : Domain) : m.val p = p.m := rfl
@[simp] theorem val_w (p : Domain) : w.val p = p.w := rfl

@[simp] theorem val_sum {n : ℕ} (f : Fin n → Scalar) (p : Domain) :
    (sum f).val p = ∑ i, (f i).val p := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,val_add,ih,Fin.sum_univ_succ]

#print axioms sound
#print axioms sound_eq
#print axioms val_sum
end Scalar
end
end PC3461.Evans.Symbol
