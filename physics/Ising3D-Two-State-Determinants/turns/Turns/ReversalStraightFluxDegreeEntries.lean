import Turns.ReversalStraightFluxDegreeBasic

/-! # Charge bounds for normalized diagonals and crossings -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Tensor MvPolynomial
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K] {m : ℕ}
variable {s : State (Ring K)} {i j : Site (Ring K)}

namespace Charge
open Tall

theorem Param.diag (h : Param m s) (hi : Point m i) : Near m (Adjust.diag s i) := by
  rw [Adjust.diag]
  split
  · have b := ((h.a.sub (h.ρ.mono (by decide))).sub (h.linear.mul hi.phase)).add
      ((two.mul h.p).mono (by decide))
    exact Near.one.plus ((b.mul hi.u).mono (by decide))
  · rename_i hp
    rw [Tensor.H, ite_eq_right hp]
    have b := (Near.one.plus (h.r.mono (by decide))).minus (hi.W.mono (by decide))
    have c := (b.plus (h.d.mono (by decide))).plus (((eight.mul h.ρ).mul h.e).mono (by decide))
    exact c.plus ((h.linear.mul (hi.excess h)).mono (by decide))

theorem Param.U (h : Param m s) (hi : Point m i) : Tall m 1 (Tensor.U s i) := by
  rw [Tensor.U]
  split
  · have e := h.square.mul hi.phase
    have b := (((h.B.mul hi.w).add h.ℓ).mono (show (3:ℤ) ≤ 4+0 by decide)).add e
    exact (((b.sub ((two.mul h.q).mono (by decide))).neg.mul hi.u).mono (by decide))
  · have b := (((h.B.mul hi.W).mono (show (4:ℤ) ≤ 4+2 by decide)).add h.c).sub
      (((four.mul h.ρ).mul h.e).mono (by decide))
    exact (b.add ((h.square.mul (hi.excess h)).mono (by decide))).mono (by decide)

theorem Param.cross (h : Param m s) (hi : Point m i) (hj : Point m j) :
    Tall m 1 (Tensor.cross s i j) := by
  have a := ((h.low.pow 2).mul hi.z).mul hj.z
  have b := (hi.w.sub hj.w).pow 2
  rw [Tensor.cross]
  split_ifs
  · exact (a.mul ((((h.E.mul b).mul hi.u).mul hj.u).neg)).mono (by decide)
  · exact (a.mul ((h.e.mul b).mul hi.u)).mono (by decide)
  · exact (a.mul ((h.e.mul b).mul hj.u)).mono (by decide)
  · exact (a.mul ((h.E.mul ((hi.W.sub hj.W).pow 2)).neg)).mono (by decide)

theorem Param.mixed (h : Param m s) (hi : Point m i) (hj : Point m j) :
    Tall m 1 (Adjust.mixed s i j) := by
  have a := ((h.low.pow 2).mul hj.z).mul h.e
  have b := (h.a.mono (show (0:ℤ) ≤ 3 by decide)).sub hj.w
  have u := (h.T.add ((two.mul b).mono (by decide))).mul hi.u
  have c := (hi.z.sub (Tall.one.mono (by decide))).mul
    ((Tall.one.mono (show (-1:ℤ) ≤ 0 by decide)).add u)
  have d := ((b.pow 2).mul hi.u).mul hi.z
  exact a.mul (c.add (d.mono (by decide)))

theorem Param.pair (h : Param m s) (hi : Point m i) (hj : Point m j) :
    Tall m 1 (Adjust.pair s i j) := by
  rw [Adjust.pair]
  split_ifs
  · exact h.cross hi hj
  · exact h.mixed hi hj
  · exact h.mixed hj hi
  · exact h.cross hi hj

end Charge
end Turns.Reversal.Straight.Infinity.Jet

