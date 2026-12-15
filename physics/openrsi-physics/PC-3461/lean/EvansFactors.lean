import EvansWord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The common denominators used by the coordinate calculation. The
independent variables are radius r, positive frequency w, and latitude m.
For some change-of-variable checks the latter two slots are reused. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace PC3461.Evans.Symbol

structure Domain extends Point where
  hr : 0 < r
  hw : 0 < w
  hm : m ∈ Set.Ioo (-1:ℝ) 1

theorem Domain.hv (p : Domain) : 0 < 1 - p.m^2 := by
  nlinarith [mul_pos (sub_pos.mpr p.hm.2) (sub_pos.mpr p.hm.1)]

structure Den where
  c : ℕ := 1
  r : ℕ := 0
  x : ℕ := 0
  a : ℕ := 0
  z : ℕ := 0
  v : ℕ := 0
  w : ℕ := 0
  hc : 0 < c := by decide

namespace Den
noncomputable def val (d : Den) (p : Domain) :=
  (d.c:ℝ) * p.r^d.r * (5*p.r+7)^d.x * (5*p.r+26)^d.a *
    (125*p.r^2 + 350*p.r + 1176)^d.z * (1-p.m^2)^d.v * p.w^d.w

theorem pos (d : Den) (p : Domain) : 0 < d.val p := by
  have hr := p.hr
  have hv := p.hv
  have hw := p.hw
  have hc := d.hc
  unfold val
  positivity

def mul (d e : Den) : Den :=
  ⟨d.c*e.c,d.r+e.r,d.x+e.x,d.a+e.a,d.z+e.z,d.v+e.v,d.w+e.w,Nat.mul_pos d.hc e.hc⟩

def join (d e : Den) : Den :=
  ⟨Nat.lcm d.c e.c,max d.r e.r,max d.x e.x,max d.a e.a,max d.z e.z,max d.v e.v,
    max d.w e.w,Nat.lcm_pos d.hc e.hc⟩

def diff (d e : Den) (hc : e.c ∣ d.c) : Den :=
  ⟨d.c/e.c,d.r-e.r,d.x-e.x,d.a-e.a,d.z-e.z,d.v-e.v,d.w-e.w,
    Nat.div_pos (Nat.le_of_dvd d.hc hc) e.hc⟩

def left (d e : Den) := (d.join e).diff d (Nat.dvd_lcm_left d.c e.c)
def right (d e : Den) := (d.join e).diff e (Nat.dvd_lcm_right d.c e.c)

theorem mul_val (d e : Den) (p : Domain) :
    (d.mul e).val p = d.val p * e.val p := by
  simp only [val,mul,Nat.cast_mul,pow_add]
  ring

theorem left_eq (d e : Den) : d.mul (d.left e) = d.join e := by
  simp only [mul, left, diff, join, Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _),
    Nat.add_sub_of_le (le_max_left _ _)]

theorem right_eq (d e : Den) : e.mul (d.right e) = d.join e := by
  simp only [mul, right, diff, join, Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _),
    Nat.add_sub_of_le (le_max_right _ _)]

def wr (l : Layout) := Word.single l ⟨1,1,0,0⟩
def ww (l : Layout) := Word.single l ⟨1,0,1,0⟩
def wm (l : Layout) := Word.single l ⟨1,0,0,1⟩

theorem valid_r (l : Layout) (p : Domain) : Word.Valid l p.toPoint (wr l) p.r := by
  simpa [Term.val] using! Word.valid_single l p.toPoint ⟨1,1,0,0⟩
theorem valid_w (l : Layout) (p : Domain) : Word.Valid l p.toPoint (ww l) p.w := by
  simpa [Term.val] using! Word.valid_single l p.toPoint ⟨1,0,1,0⟩
theorem valid_m (l : Layout) (p : Domain) : Word.Valid l p.toPoint (wm l) p.m := by
  simpa [Term.val] using! Word.valid_single l p.toPoint ⟨1,0,0,1⟩

def wx (l : Layout) := ((Word.int 5).times (wr l)).plus (Word.int 7)
def wa (l : Layout) := ((Word.int 5).times (wr l)).plus (Word.int 26)
def wz (l : Layout) :=
  (((Word.int 125).times ((wr l).power 2)).plus ((Word.int 350).times (wr l))).plus
    (Word.int 1176)
def wv (l : Layout) := (Word.int 1).plus ((Word.int (-1)).times ((wm l).power 2))

def word (d : Den) (l : Layout) :=
  ((((((Word.int d.c).times ((wr l).power d.r)).times ((wx l).power d.x)).times
    ((wa l).power d.a)).times ((wz l).power d.z)).times ((wv l).power d.v)).times
      ((ww l).power d.w)

theorem valid (d : Den) (l : Layout) (p : Domain) :
    Word.Valid l p.toPoint (d.word l) (d.val p) := by
  have vi := Word.valid_int l p.toPoint
  have vr := valid_r l p
  have vm := valid_m l p
  have vx := ((vi 5).times vr).plus (vi 7)
  have va := ((vi 5).times vr).plus (vi 26)
  have vz := (((vi 125).times (vr.power 2)).plus ((vi 350).times vr)).plus (vi 1176)
  have vv := (vi 1).plus ((vi (-1)).times (vm.power 2))
  have h := ((((((vi d.c).times (vr.power d.r)).times (vx.power d.x)).times
    (va.power d.a)).times (vz.power d.z)).times (vv.power d.v)).times ((valid_w l p).power d.w)
  simpa only [Int.cast_natCast,Int.cast_ofNat,Int.cast_neg,Int.cast_one,neg_one_mul,
    ← sub_eq_add_neg] using! h

#print axioms mul_val
#print axioms valid
end Den
end PC3461.Evans.Symbol
