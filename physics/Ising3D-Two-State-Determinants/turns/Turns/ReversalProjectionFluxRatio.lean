import Turns.ReversalStraightMarkEval
import Turns.ReversalProjectionProjectChart

/-!
# The exact relation between two straight normalizations

Changing the active inverse multiplies the corresponding determinant
row by a scalar. We keep the three scalar denominators on both sides,
so the identities hold even for truncated geometric inverses.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Ratio
open Tensor Infinity.Jet

variable {R : Type*} [CommRing R] (s : State R) (i j : Site R) (u v a b : R)

def replace (i : Site R) (u : R) := {i with u := u}

def den (i : Site R) :=
  if i.active then (-s.T+i.w-s.ρ)*i.u else 1+s.r-i.W

def unit (i : Site R) (u a : R) :=
  if i.active then (-s.T+i.w-s.ρ)*(u*a) else (1+s.r-i.W)*a

theorem h :
    H s (replace i u) * a * den s i = H s i * unit s i u a := by
  unfold H den unit replace phase excess
  dsimp
  split <;> ac_rfl

theorem mix :
    Tensor.U s (replace i u) * a * den s i = Tensor.U s i * unit s i u a := by
  unfold Tensor.U den unit replace phase excess
  dsimp
  split <;> ac_rfl

theorem pair :
    cross s (replace i u) (replace j v) * a * b * den s i * den s j =
      cross s i j * unit s i u a * unit s j v b := by
  unfold cross den unit replace
  dsimp
  split_ifs <;> (try simp only [mul_neg,neg_mul]) <;> ac_rfl

def result (i : Fin 3 → Site R) (u a : Fin 3 → R) :=
  let f := fun j => replace (i j) (u j)
  tri (H s (f 0)*a 0) (H s (f 1)*a 1) (H s (f 2)*a 2)
    (Tensor.U s (f 0)*a 0) (Tensor.U s (f 1)*a 1) (Tensor.U s (f 2)*a 2)
    (cross s (f 0) (f 1)*a 0*a 1)
    (cross s (f 1) (f 2)*a 1*a 2)
    (cross s (f 2) (f 0)*a 2*a 0)

def three (f : Fin 3 → R) := f 0*f 1*f 2

theorem ratio (i : Fin 3 → Site R) (u a : Fin 3 → R) :
    result s i u a * three (fun j => den s (i j)) =
      value s (i 0) (i 1) (i 2) * three (fun j => unit s (i j) (u j) (a j)) := by
  simp only [result,three,value]
  rw [← Mark.Data.Correct.tri_mult, ← Mark.Data.Correct.tri_mult]
  simp only [h,mix,pair]

end Turns.Reversal.Straight.Flux.Ratio
