import Turns.ReversalSharedRemaining

/-!
# Local diagnostic for the order-fourteen cutoff

In the normalized x-chart, set x = z, b = Ez, r = E²z³R,
j = i - 2br = E²z⁵I and s² = z²Y. After removing the common factor
E⁴z^(k+4+min(k,3)), the five moment equations at degrees 6 through 14
satisfy the strict multivariate Hensel inequalities at the sample below.
The finite arithmetic is certified here. The analytic Hensel lifting and
rationality of any resulting multiplier are separate questions.
-/
namespace Turns.Reversal.Shared.LocalSample
open Ux (Mon)

def zdeg (k : ℕ) (m : Mon) : ℕ := m.e + 3*m.r + edeg k m + 5*m.i

def Edeg (k : ℕ) (m : Mon) : ℕ := edeg k m + 2*m.r + 2*m.i

def off (k : ℕ) := k + 4 + min k 3

def valid (k : ℕ) (m : Mon) : Bool :=
  decide (off k ≤ zdeg k m ∧ 4 ≤ Edeg k m)

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem no_truncation : (List.range 6).all (fun k => (Ub.raw k).all (valid k)) = true := by
  decide +kernel

structure Term where
  c : ℤ
  z : ℕ
  e : ℕ
  r : ℕ
  i : ℕ
  y : ℕ

def lhs (k : ℕ) (m : Mon) : Term :=
  ⟨m.c,zdeg k m - off k,Edeg k m - 4,m.r,m.i,0⟩

def rhs (k : ℕ) (m : Mon) : Term :=
  ⟨-Residue.pressure (2*k+4)*m.c,zdeg 0 m - off 0 + (k-min k 3),
    Edeg 0 m - 4,m.r,m.i,k⟩

def row (k : ℕ) : List Term := (Ub.raw k).map (lhs k) ++ (Ub.raw 0).map (rhs k)

variable {R : Type*} [CommRing R]

def atTerm (z E r i y : R) (m : Term) : R :=
  (m.c:R) * z^m.z * E^m.e * r^m.r * i^m.i * y^m.y

def residual (k : ℕ) (z E r i y : R) :=
  ((row k).map (atTerm z E r i y)).sum

def diff (j : ℕ) (m : Term) : Term :=
  match j with
  | 0 => {m with c := m.c*m.z, z := m.z-1}
  | 1 => {m with c := m.c*m.e, e := m.e-1}
  | 2 => {m with c := m.c*m.r, r := m.r-1}
  | 3 => {m with c := m.c*m.i, i := m.i-1}
  | _ => {m with c := m.c*m.y, y := m.y-1}

def sample (m : Term) := atTerm (14982:ℤ) 33961 2673 20808 152242 m

def values : List ℤ := [1,2,3,4,5].map fun k => ((row k).map sample).sum % (3^11)

theorem vanishing : values = [0,0,0,0,0] := by decide +kernel

theorem amplitude : (((Ub.raw 0).map (sample ∘ lhs 0)).sum % 3) = 1 := by decide +kernel

def jac : List (List ℤ) := [1,2,3,4,5].map fun k =>
  (List.range 5).map fun a => ((row k).map (sample ∘ diff a)).sum % (3^6)

theorem derivative_table : jac =
    [[81,598,351,54,685],[99,598,117,294,173],[198,673,342,357,180],
     [531,303,648,723,132],[66,9,162,370,126]] := by decide +kernel

def matrix : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun a b => ((jac[a.val]?.getD [])[b.val]?).getD 0

theorem det_residue : matrix.det % 3^6 = 486 := by
  rw [matrix, derivative_table, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_four, Matrix.det_succ_row_zero (n:=3), Matrix.det_fin_three]
  norm_num [Matrix.submatrix, Fin.succAbove]

end Turns.Reversal.Shared.LocalSample
