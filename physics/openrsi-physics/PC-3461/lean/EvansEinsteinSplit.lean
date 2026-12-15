import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Radial ADM reduction in coordinates. The index none is the normal coordinate u.
The scalar n is the square of the lapse, ell is its logarithmic derivative divided
by two. D and A are the first and second coordinate derivatives of the slice metric.
The tangential first derivatives of the slice metric are unrestricted. -/

open Matrix Finset
open scoped Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace PC3461.Evans.Einstein

abbrev I := Fin 4
abbrev M := Matrix I I ℝ
abbrev Triple (ι : Type) := ι → ι → ι → ℝ

/-- Levi-Civita formula at a coordinate jet with inverse B and metric derivatives V. -/
def christoffel {ι : Type} [Fintype ι] (B : Matrix ι ι ℝ) (V : Triple ι) : Triple ι :=
  fun i j k => (∑ r, B i r * (V j r k + V k r j - V r j k)) / 2

def invBlock (n : ℝ) (B : M) : Matrix (Option I) (Option I) ℝ :=
  Matrix.of fun i j => match i, j with
    | none, none => n⁻¹
    | some r, some s => B r s
    | _, _ => 0

def firstBlock (n ell : ℝ) (D : M) (V : Triple I) : Triple (Option I)
  | none, none, none => 2 * n * ell
  | none, some i, some j => D i j
  | some k, some i, some j => V k i j
  | _, _, _ => 0

def conn (n ell : ℝ) (D U : M) (C : Triple I) : Triple (Option I)
  | none, none, none => ell
  | none, some i, some j => -(D i j)/(2*n)
  | some r, none, some j => U r j / 2
  | some r, some j, none => U r j / 2
  | some r, some i, some j => C r i j
  | _, _, _ => 0

theorem christoffel_split {n : ℝ} (hn : n ≠ 0) (ell : ℝ) (B D : M) (V : Triple I) :
    christoffel (invBlock n B) (firstBlock n ell D V) =
      conn n ell D (B*D) (christoffel B V) := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp [christoffel, invBlock, firstBlock, Fintype.sum_option, conn, Matrix.mul_apply]
  all_goals field_simp

/-- Radial derivative of the normal Christoffel symbol needed by tangential Ricci. -/
theorem christoffel_dot {n d : ℝ → ℝ} {u ell a : ℝ}
    (hn : n u ≠ 0) (hn' : HasDerivAt n (2 * n u * ell) u) (hd : HasDerivAt d a u) :
    HasDerivAt (fun x => -(d x)/(2*n x)) ((-a + 2 * ell * d u)/(2*n u)) u := by
  refine (HasDerivAt.div hd.neg (hn'.const_mul 2) (mul_ne_zero (by norm_num) hn)).congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

def quadratic {ι : Type} [Fintype ι] (C : Triple ι) (i j : ι) :=
  ∑ k, ∑ l, (C k k l * C l i j - C k j l * C l i k)

theorem quadratic_split (n ell : ℝ) (D U : M) (C : Triple I) (i j : I)
    (hd : Dᵀ = D) (hu : Uᵀ * D = D * U) :
    quadratic (conn n ell D U C) (some i) (some j) =
      quadratic C i j +
      (-(ell + U.trace / 2) * D i j + (D*U) i j)/(2*n) := by
  have d (i j : I) : D j i = D i j := congrArg (fun a : M => a i j) hd
  have h₁ : (∑ k, D j k * U k i) = (D * U) i j := by
    rw [← hu, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [transpose_apply, d j k, mul_comm])
  have h₂ : (∑ k, U k j * D i k) = (D * U) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  simp only [quadratic, Fintype.sum_option, conn, zero_mul, zero_sub,
    Finset.sum_add_distrib]
  have h₃ : (∑ k, -(-D j k / (2*n) * (U k i / 2))) = (D * U) i j / (4*n) := by
    rw [← h₁, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have h₄ : (∑ k, (U k k / 2 * (-D i j / (2*n)) - U k j / 2 * (-D i k / (2*n)))) =
      (-(U.trace/2) * D i j + (D * U) i j / 2)/(2*n) := by
    rw [← h₂]
    simp only [Matrix.trace, diag_apply, Finset.sum_div, ← Finset.sum_neg_distrib,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [h₃, h₄]
  ring


/-- T k l i j represents ∂k Γˡᵢⱼ. -/
def ric {ι : Type} [Fintype ι] (C : Triple ι) (T : ι → Triple ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (∑ k, (T k k i j - T j k i k)) + quadratic C i j

def slice (T : Option I → Triple (Option I)) : I → Triple I :=
  fun k l i j => T (some k) (some l) (some i) (some j)

def tangential (n ell : ℝ) (R D A U : M) : M :=
  R + (1 / (2*n)) • (-A + (ell - U.trace / 2) • D + D * U)

/-- Decompose the five-coordinate tangential Ricci contraction, keeping
the complete four-coordinate intrinsic Ricci term. The two hypotheses
on T are the normal Christoffel derivative above and ∂j Γᵘᵢᵤ = 0. -/
theorem ric_split (n ell : ℝ) (B D A : M) (V : Triple I) (T : Option I → Triple (Option I))
    (hn : n ≠ 0) (hd : Dᵀ = D) (hb : Bᵀ = B)
    (ht : ∀ i j, T none none (some i) (some j) = (-A i j + 2 * ell * D i j)/(2*n))
    (hz : ∀ i j, T (some j) none (some i) none = 0) (i j : I) :
    ric (christoffel (invBlock n B) (firstBlock n ell D V)) T (some i) (some j) =
    tangential n ell (ric (christoffel B V) (slice T)) D A (B * D) i j := by
  have hu : (B * D)ᵀ * D = D * (B * D) := by rw [transpose_mul, hd, hb, Matrix.mul_assoc]
  rw [christoffel_split hn]
  simp only [tangential, ric, of_apply, Fintype.sum_option, ht, hz, slice, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, quadratic_split n ell D (B*D) _ i j hd hu]
  ring

#print axioms christoffel_split
#print axioms christoffel_dot
#print axioms quadratic_split
#print axioms ric_split

end PC3461.Evans.Einstein
