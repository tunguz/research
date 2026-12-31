import Turns.CycleRowRoot
import Turns.CycleResidueInterface

/-!
# Six integral coordinates for every cyclic rooted moment

The four channels encode a fixed pattern in the two internal labels.
Left multiplication by any allowed transition preserves the pattern, so
the recurrence only needs the off-diagonal product. No division by six,
cancellation of off-diagonal entries or choice of a square root is needed.
-/

namespace Turns.CycleRow
noncomputable section

open Residue (Var)
open Walk
open MvPolynomial (X eval₂Hom)
abbrev ZPoly := MvPolynomial Var ℤ
abbrev Channels (R : Type*) := Fin 4 → R

variable {R S : Type*} [CommRing R] [CommRing S]

def blocks (z : Var → R) (i u v : R) : Blocks R :=
  rule !![z .a + i*z .b,0;0,z .a - i*z .b]
    !![(1-i)*z .c,0;0,(1+i)*z .c]
    (cyclicTurns !![z .x + i*z .y,u;v,z .x - i*z .y]
      !![z .x + i*z .y,-u;-v,z .x - i*z .y])

def mat (i u v : R) : Channels R →+ Mat R where
  toFun f := !![f 0 + i*f 1, u*(f 2 + i*f 3);
                v*(f 2 - i*f 3), f 0 - i*f 1]
  map_zero' := by ext l m; fin_cases l <;> fin_cases m <;> simp
  map_add' f g := by ext l m; fin_cases l <;> fin_cases m <;> simp <;> ring

theorem trace_mat (i u v : R) (f : Channels R) :
    (mat i u v f).trace = 2*f 0 := by
  simp [mat, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Prepend one step of weight (A,B,k) to the remaining path. -/
def advance (d A B k : R) (f : Channels R) : Channels R :=
  ![A*f 0 - B*f 1 + k*d*f 2, A*f 1 + B*f 0 - k*d*f 3,
    A*f 2 - B*f 3 + k*f 0, A*f 3 + B*f 2 - k*f 1]

theorem mat_advance {i u v d : R} (hi : i^2 = -1) (hd : u*v = d)
    (A B k : R) (f : Channels R) :
    mat i u v (advance d A B k f) =
      !![A+i*B,k*u;k*v,A-i*B] * mat i u v f := by
  subst d
  ext l m
  fin_cases l <;> fin_cases m <;>
    simp [advance, mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    rw [hi] <;> ring

def prepend (z : Var → R) (r s : Ray) (f : Channels R) : Channels R :=
  if r = s then advance (z .d) (z .a) (z .b) 0 f
  else if rev r = s then advance (z .d) (z .c) (-z .c) 0 f
  else advance (z .d) (z .x) (z .y) (if s.1 = r.1+1 then 1 else -1) f

theorem mat_prepend {z : Var → R} {i u v : R} (hi : i^2 = -1) (hd : u*v = z .d)
    (r s : Ray) (f : Channels R) :
    mat i u v (prepend z r s f) = blocks z i u v r s * mat i u v f := by
  unfold prepend blocks rule cyclicTurns
  split_ifs <;> rw [mat_advance hi hd] <;>
    simp [add_mul, sub_eq_add_neg]

def start : Channels R := ![1,0,0,0]
def root : Ray := (0,true)

def suffix (z : Var → R) : ℕ → Ray → Site → Channels R
  | 0, r, p => if r = root ∧ p = 0 then start else 0
  | n+1, r, p => ∑ s : Ray, prepend z r s (suffix z n s (-step r + p))

theorem mat_suffix {z : Var → R} {i u v : R} (hi : i^2 = -1) (hd : u*v = z .d)
    (n : ℕ) (r : Ray) (p : Site) :
    mat i u v (suffix z n r p) = walkBlock (blocks z i u v) n r root p := by
  induction n generalizing r p with
  | zero =>
    rw [suffix, walkBlock_zero]
    split
    · ext l m; fin_cases l <;> fin_cases m <;> simp [mat, start]
    · exact map_zero _
  | succ n ih =>
    rw [suffix, walkBlock_succ, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [mat_prepend hi hd, ih]

def rooted (z : Var → R) (n : ℕ) := 2 * suffix z n root 0 0

def T : ℕ → ZPoly := rooted X

theorem map_advance (φ : R →+* S) (d A B k : R) (f : Channels R) :
    φ ∘ advance d A B k f = advance (φ d) (φ A) (φ B) (φ k) (φ ∘ f) := by
  funext j
  fin_cases j <;> simp [advance]

theorem map_prepend (φ : R →+* S) (z : Var → R) (r s : Ray) (f : Channels R) :
    φ ∘ prepend z r s f = prepend (φ ∘ z) r s (φ ∘ f) := by
  unfold prepend
  split_ifs <;> rw [map_advance] <;> simp

theorem map_suffix (φ : R →+* S) (z : Var → R) (n : ℕ) (r : Ray) (p : Site) :
    φ ∘ suffix z n r p = suffix (φ ∘ z) n r p := by
  induction n generalizing r p with
  | zero =>
    rw [suffix, suffix]
    split
    · funext j; fin_cases j <;> simp [start]
    · funext j; simp
  | succ n ih =>
    rw [suffix, suffix]
    funext j
    simp only [Function.comp_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrFun ((map_prepend φ z r s _).trans
      (congrArg (prepend (φ ∘ z) r s) (ih s (-step r+p)))) j

theorem map_rooted (φ : R →+* S) (z : Var → R) (n : ℕ) :
    φ (rooted z n) = rooted (φ ∘ z) n := by
  rw [rooted, rooted, map_mul, map_ofNat, ← map_suffix]
  rfl

theorem eval_T (z : Var → R) (n : ℕ) :
    eval₂Hom (Int.castRingHom R) z (T n) = rooted z n := by
  rw [T, map_rooted]
  congr 1; funext j; simp

/-- Integral rooted polynomial for every order and arbitrary ring. -/
theorem moment_row (z : Var → R) (i u v : R) (hi : i^2 = -1) (hd : u*v = z .d)
    (n : ℕ) : moment (blocks z i u v) n =
      6 * eval₂Hom (Int.castRingHom R) z (T n) := by
  rw [eval_T, rooted, ← trace_mat i u v, mat_suffix hi hd]
  exact moment_rooted _ _ _ _ _

theorem moment_coordinates {p : Fin 7 → R} {i : R} {z : Var → R}
    (h : CycleResidue.Coordinates p i z) (n : ℕ) :
    moment (CyclicDescent.model p) n = 6 * eval₂Hom (Int.castRingHom R) z (T n) := by
  rw [CyclicDescent.model, h.h0, h.h1, h.h2, h.h3, h.h4, h.h5]
  exact moment_row z i (p 6) (p 6) h.hi (by rw [← sq, h.h6]) n

end
end Turns.CycleRow
