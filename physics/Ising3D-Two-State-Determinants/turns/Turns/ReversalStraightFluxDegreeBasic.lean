import Turns.ReversalStraightFluxRaw
import Turns.ReversalStraightFluxTall

/-! # Combined degrees of the straight determinant entries

Both the original and the normalized determinant are congruent to one
up to positive combined degree. The estimate includes the signed powers
of each phase, and holds for every geometric truncation (even zero).
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Tensor MvPolynomial
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K] {m : ℕ} {a b : ℤ}
variable {x y : Ring K} {s : State (Ring K)} {i j : Site (Ring K)}

namespace Charge

def Near (m : ℕ) (x : Ring K) : Prop := Tall m 1 (1-x)

theorem Near.one : Near m (1 : Ring K) := by
  rw [Near, sub_self]; exact Tall.zero

theorem Near.low (h : Near m x) : Tall m 0 x := by
  rw [Near] at h
  simpa only [sub_sub_cancel] using Tall.one.sub (h.mono (show (0 : ℤ) ≤ 1 by decide))

theorem Near.plus (h : Near m x) (k : Tall m 1 y) : Near m (x+y) := by
  rw [Near, ← sub_sub]; exact Tall.sub h k

theorem Near.minus (h : Near m x) (k : Tall m 1 y) : Near m (x-y) := by
  rw [Near, show (1 : Ring K)-(x-y) = (1-x)+y by ring]; exact Tall.add h k

theorem Near.times (h : Near m x) (k : Near m y) : Near m (x*y) := by
  rw [Near, show (1 : Ring K)-x*y = (1-x)+x*(1-y) by ring]
  exact Tall.add h (h.low.mul (show Tall m 1 (1-y) from k))

theorem Near.diff (h : Near m x) (k : Near m y) : Tall m 1 (x-y) := by
  rw [show x-y=(1-y)-(1-x) by ring]; exact Tall.sub k h

open Tall

theorem tallTri {h₀ h₁ h₂ u₀ u₁ u₂ c₀₁ c₁₂ c₂₀ : Ring K}
    (a : Near m h₀) (b : Near m h₁) (c : Near m h₂)
    (u : Tall m 1 u₀) (v : Tall m 1 u₁) (w : Tall m 1 u₂)
    (ab : Tall m 1 c₀₁) (bc : Tall m 1 c₁₂) (ca : Tall m 1 c₂₀) :
    Near m (tri h₀ h₁ h₂ u₀ u₁ u₂ c₀₁ c₁₂ c₂₀) := by
  have q₀ := (a.times b).times c
  have q₁ := q₀.minus (((a.low.mul v).mul w).mono (by decide))
  have q₂ := q₁.minus (((b.low.mul w).mul u).mono (by decide))
  have q₃ := q₂.minus (((c.low.mul u).mul v).mono (by decide))
  have q₄ := q₃.minus ((((two.mul u).mul v).mul w).mono (by decide))
  have q₅ := q₄.plus (ab.mul (c.plus w).low)
  have q₆ := q₅.plus (bc.mul (a.plus u).low)
  exact q₆.plus (ca.mul (b.plus v).low)

structure Param (m : ℕ) (s : State (Ring K)) : Prop where
  ρ : Tall m 4 s.ρ
  a : Tall m 3 s.a
  p : Tall m 4 s.p
  E : Tall m 4 s.E
  q : Tall m 4 s.q
  B : Tall m 4 s.B
  ℓ : Tall m 4 s.ℓ
  T : Tall m (-1) s.T
  r : Tall m 4 s.r
  d : Tall m 4 s.d
  e : Tall m 4 s.e
  c : Tall m 4 s.c

structure Point (m : ℕ) (i : Site (Ring K)) : Prop where
  w : Tall m 0 i.w
  W : Tall m 2 i.W
  z : Tall m (-1) i.z
  u : Tall m 0 i.u

theorem Point.phase (h : Point m i) : Tall m (-1) (Tensor.phase i) :=
  ((h.w.sub two).pow 2).mul h.z

theorem Point.excess (g : Param m s) (h : Point m i) : Tall m 1 (Tensor.excess s i) :=
  ((h.W.mul h.w).sub ((four.mul g.ρ).mono (by decide))).mul h.z

theorem Param.linear (h : Param m s) : Tall m 4 (s.p+2*s.ρ*s.E) :=
  h.p.add (((two.mul h.ρ).mul h.E).mono (by decide))

theorem Param.square (h : Param m s) : Tall m 4 (s.q-s.ρ*s.E) :=
  h.q.sub ((h.ρ.mul h.E).mono (by decide))

theorem Param.low (h : Param m s) : Tall m 0 (1-s.a) :=
  Tall.one.sub (h.a.mono (by decide))

theorem Param.rawH (h : Param m s) (hi : Point m i) (hy : Tall m 1 y) :
    Near m (Tensor.rawH s i y) := by
  have h₀ := Near.one.plus (hy.mul ((h.ρ.mono (show (0:ℤ) ≤ 4 by decide)).sub hi.w))
  have h₁ := (h.linear.mul hi.phase).sub ((two.mul h.p).mono (by decide))
  exact h₀.plus ((hy.mul h₁).mono (by decide))

theorem Param.rawF (h : Param m s) (hi : Point m i) (hy : Tall m 1 y) :
    Near m (Tensor.rawF s i y) := by
  have h₀ := Near.one.plus (hy.mul ((h.ρ.mono (show (0:ℤ) ≤ 4 by decide)).sub hi.w))
  have h₁ := h₀.plus ((hy.mul ((h.B.mul hi.w).add h.ℓ)).mono (by decide))
  have h₂ := ((h.p.add h.q).add ((h.ρ.mul h.E).mono (by decide))).mul hi.phase
  exact h₁.plus ((hy.mul (h₂.sub (((two.mul h.p).add (two.mul h.q)).mono (by decide)))).mono (by decide))

theorem Param.rawPair (h : Param m s) (hi : Point m i) (hj : Point m j)
    (hy : Tall m 1 y) : Tall m 1 (-(Tensor.rawPair s i j y)) :=
  (((hy.pow 2).mul ((h.E.mul (h.low.pow 2)).mul
    (((hi.w.sub hj.w).pow 2).mul (hi.z.mul hj.z)))).mono (by decide)).neg
end Charge
end Turns.Reversal.Straight.Infinity.Jet

