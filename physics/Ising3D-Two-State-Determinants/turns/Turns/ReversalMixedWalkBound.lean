import Turns.ReversalMixedWalkRadix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Dimension and coefficient bounds before signed digit extraction. -/
namespace Turns.ReversalMixed.Walks

variable {R : Type*} [CommRing R]
variable {x y z : R}

structure Valid (x y z : R) (p : Inputs ℤ) (q : Inputs R) : Prop where
  a : Good x y z 1 4 p.a q.a
  b : Good x y z 1 7 p.b q.b
  c : Good x y z 1 4 p.c q.c
  d : Good x y z 2 16 p.d q.d
  e : Good x y z 2 4 p.e q.e
  f : Good x y z 2 8 p.f q.f
  g : Good x y z 2 22 p.g q.g
  h : Good x y z 2 16 p.h q.h
  i : Good x y z 2 16 p.i q.i

def input (j : Bool) := params j base (base^15) (base^225)

theorem valid_params (j : Bool) : Valid x y z (input j) (params j x y z) := by
  have X : Good x y z 1 1 base x := by
    simpa only [Int.cast_one, one_mul, pow_one, pow_zero, mul_one, show code 1 0 0 = 1 by decide]
      using (Good.mono (d:=1) (C:=1) (x:=x) (y:=y) (z:=z) 1 0 0 1 (by decide) (by decide)
        (by decide) (by decide))
  have Y : Good x y z 1 1 (base^15) y := by
    simpa only [Int.cast_one, one_mul, pow_one, pow_zero, mul_one, show code 0 1 0 = 15 by decide]
      using (Good.mono (d:=1) (C:=1) (x:=x) (y:=y) (z:=z) 0 1 0 1 (by decide) (by decide)
        (by decide) (by decide))
  have const (t d : ℤ) (ht : 0 ≤ t) (hd : 0 ≤ d) : Good x y z d t t (t : R) := by
    simpa only [pow_zero,mul_one,show code 0 0 0 = 0 by decide] using
      (Good.mono (d:=d) (C:=t) (x:=x) (y:=y) (z:=z) 0 0 0 t
        (by simpa) (by simpa) (by simpa) (le_of_eq (abs_of_nonneg ht)))
  have one : Good x y z 1 1 1 1 := by simpa using const 1 1 (by decide) (by decide)
  have two : Good x y z 0 2 2 2 := by simpa using const 2 0 (by decide) (by decide)
  have three : Good x y z 0 3 3 3 := by simpa using const 3 0 (by decide) (by decide)
  have four : Good x y z 0 4 4 4 := by simpa using const 4 0 (by decide) (by decide)
  -- (1+K) r and K(1 - (1+K) r) really have degree one and two per
  -- coordinate. Treating K and r as if they shared the same variable
  -- here would lose a power in the degree budget.
  have xy : Good x y z 1 1 (base * base^15) (x*y) := by
    simpa only [Int.cast_one, one_mul, pow_one, pow_zero, mul_one, show code 1 1 0 = 1+15 by decide,
      pow_add] using (Good.mono (d:=1) (C:=1) (x:=x) (y:=y) (z:=z) 1 1 0 1 (by decide)
        (by decide) (by decide) (by decide))
  have ky : Good x y z 1 2 ((1+base)*base^15) ((1+x)*y) := by
    simp only [add_mul, one_mul]
    exact Y.add xy
  have b : Good x y z 1 7 ((base^15)*(if j then 3*(1+base)-1 else 2-3*(1+base)))
      (y*(if j then 3*(1+x)-1 else 2-3*(1+x))) := by
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert (Y.neg.sub (three.mul xy)).weaken (e:=1) (D:=7) (by decide) (by decide) using 1 <;> ring
    · convert ((three.mul ky).sub Y).weaken (e:=1) (D:=7) (by decide) (by decide) using 1 <;> ring
  have rp : Good x y z 2 3 (base^15*(base*(1-(1+base)*base^15))) (y*(x*(1-(1+x)*y))) := by
    rw [← mul_assoc, ← mul_assoc y, mul_comm (base^15) base, mul_comm y x]
    exact xy.mul (one.sub ky)
  have rq : Good x y z 2 4 (base^15*(base*((if j then 1 else -2)+(1+base)*base^15)))
      (y*(x*((if j then 1 else -2)+(1+x)*y))) := by
    rw [← mul_assoc, ← mul_assoc y, mul_comm (base^15) base, mul_comm y x]
    cases j
    · exact xy.mul ((two.neg.weaken (e:=1) (D:=2) (by decide) le_rfl).add ky)
    · exact xy.mul ((one.weaken (e:=1) (D:=2) (by decide) (by decide)).add ky)
  have yl : Good x y z 2 1 (base^15 * base^225) (y*z) := by
    simpa only [Int.cast_one, one_mul, pow_one, pow_zero, mul_one, show code 0 1 1 = 15+225 by decide,
      pow_add] using (Good.mono (d:=2) (C:=1) (x:=x) (y:=y) (z:=z) 0 1 1 1 (by decide)
        (by decide) (by decide) (by decide))
  constructor <;> simp only [input,params, pow_two]
  · exact two.mul (one.add Y)
  · exact b
  · exact two.mul (Y.sub one)
  · rw [mul_assoc, mul_assoc (4:R), mul_add (base^15), mul_add y, mul_one, mul_one]
    exact four.mul ((Y.weaken (e:=2) (D:=1) (by decide) le_rfl).add rp)
  · convert two.mul (ky.mul xy) using 1 <;> ring
  · exact two.mul ((Y.sub one).mul (Y.sub one))
  · rw [mul_assoc, mul_assoc (2:R), mul_add (base^15), mul_add y]
    exact two.mul (rq.add (Y.mul b))
  · rw [mul_assoc (4:ℤ), mul_assoc (4:R)]
    exact (two.mul ((Y.mul Y).sub (one.weaken (e:=2) (D:=1) (by decide) le_rfl))).sub (four.mul rp)
  · rw [mul_assoc, mul_assoc (2:R), mul_add (base^15), mul_add y]
    exact two.mul (yl.add (Y.mul b))

end Turns.ReversalMixed.Walks
