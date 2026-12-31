import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Determinants for turns on three axis pairs

The scalar and adjugate-reciprocal constructions in `research/directional_turns/axis.md`
have a common factor. The weights `r s t` can be arbitrary, so the calculations also apply
to each of the eight sign choices in `axis_mixed.md`. All identities are polynomial over a
commutative ring. In particular, only an identity block is inverted in the Schur complement.
-/

namespace Turns.Axis

open Matrix

variable {R : Type*} [CommRing R]

/-- Two internal states on a single axis. -/
abbrev Pair (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- The scalar factor, with the three two-cycle invariants and the sum of the two
oriented three-cycle invariants. -/
def factor (r s t p₁₂ p₂₃ p₃₁ d : R) : R :=
  1 - (p₁₂ * r * s + p₂₃ * s * t + p₃₁ * t * r) - d * r * s * t

set_option maxHeartbeats 1000000 in
/-- The four-by-four Schur complement with scalar diagonal and reciprocal off-diagonal.
Direct expansion avoids division by either scalar or the determinant of `U`. -/
theorem detDouble (a b r s : R) (U : Pair R) :
    det (fromBlocks (a • 1) (-(r • U)) (-(s • adjugate U)) (b • 1)) =
      (a*b - r*s*U.det)^2 := by
  rw [← det_submatrix_equiv_self (finSumFinEquiv (m := 2) (n := 2)).symm]
  let V := !![a, 0, -(r*U 0 0), -(r*U 0 1);
              0, a, -(r*U 1 0), -(r*U 1 1);
              -(s*U 1 1), s*U 0 1, b, 0;
              s*U 1 0, -(s*U 0 0), 0, b]
  trans det V
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, submatrix_apply, finSumFinEquiv, Fin.addCases, adjugate_fin_two]
  · rw [det_succ_row_zero, Fin.sum_univ_four]
    simp [det_fin_three, det_fin_two, V, Fin.succAbove]
    ring

/-- Polarization of the two-by-two determinant. -/
theorem det_add_smul (B D : Pair R) (r : R) :
    (B + r • D).det = B.det + r * (D.adjugate * B).trace + r^2 * D.det := by
  simp only [det_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [adjugate_fin_two]
  ring

theorem adjugate_add_smul (B D : Pair R) (r : R) :
    (B + r • D).adjugate = B.adjugate + r • D.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]

private theorem adj_twice (A : Pair R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate A (by simp)]

/-- Here `A = M₁₂`, `B = M₂₃`, `C = M₃₁`. -/
theorem det_schur_turn (A B C : Pair R) (r : R) :
    (B + r • (A.adjugate * C.adjugate)).det =
      B.det + r * (A * B * C).trace + r^2 * (A.det * C.det) := by
  rw [det_add_smul, adjugate_mul_distrib, adj_twice, adj_twice,
    det_mul, det_adjugate, det_adjugate, trace_mul_cycle A B C]
  simp

/-- The three-by-three block matrix with identity diagonal and six independent turns. -/
def blocks (r s t : R) (M₁₂ M₂₃ M₃₁ M₂₁ M₃₂ M₁₃ : Pair R) :=
  fromBlocks 1
    (fromCols (-(r • M₁₂)) (-(r • M₁₃)))
    (fromRows (-(s • M₂₁)) (-(t • M₃₁)))
    (fromBlocks 1 (-(s • M₂₃)) (-(t • M₃₂)) 1)

/-- Determinant for arbitrary, possibly singular and noncommuting, two-by-two turns
with the adjugate on the reversed axis pair. -/
theorem det_adjugate_turns (A B C : Pair R) (r s t : R) :
    (blocks r s t A B C A.adjugate B.adjugate C.adjugate).det =
      factor r s t A.det B.det C.det (A * B * C).trace ^ 2 := by
  rw [blocks, det_fromBlocks_one₁₁, fromRows_mul_fromCols, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]
  trans ((1 - s*r*A.det) * (1 - t*r*C.det) -
      s*t*(B + r • (A.adjugate * C.adjugate)).det)^2
  · refine Eq.trans ?_ (detDouble _ _ _ _ _)
    congr 1
    simp only [fromBlocks_inj, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [Matrix.smul_mul,
      Matrix.mul_smul, adjugate_mul, mul_adjugate, adjugate_add_smul,
      adjugate_mul_distrib, adj_twice, smul_add, smul_smul, add_smul, neg_smul, one_smul,
      sub_eq_add_neg, neg_add, mul_assoc, mul_comm, and_self]
  · rw [det_schur_turn, factor]
    ring

/-- Reorder the six axis-state pairs by internal state. -/
private def byState : Fin 3 ⊕ Fin 3 ≃ Fin 2 ⊕ Fin 2 ⊕ Fin 2 where
  toFun := Sum.elim
    ![.inl 0, .inr (.inl 0), .inr (.inr 0)]
    ![.inl 1, .inr (.inl 1), .inr (.inr 1)]
  invFun := Sum.elim ![.inl 0, .inr 0]
    (Sum.elim ![.inl 1, .inr 1] ![.inl 2, .inr 2])
  left_inv := by intro i; rcases i with i|i <;> fin_cases i <;> rfl
  right_inv := by intro i; rcases i with i|i|i <;> fin_cases i <;> rfl

private def layer (r s t : R) (A B C D E F : Pair R) (i j : Fin 2) :=
  let δ : R := if i = j then 1 else 0
  !![δ, -(r * A i j), -(r * F i j);
     -(s * D i j), δ, -(s * B i j);
     -(t * C i j), -(t * E i j), δ]

private theorem reindex_layers (r s t : R) (A B C D E F : Pair R) :
    (blocks r s t A B C D E F).submatrix byState byState =
      fromBlocks (layer r s t A B C D E F 0 0) (layer r s t A B C D E F 0 1)
        (layer r s t A B C D E F 1 0) (layer r s t A B C D E F 1 1) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;> rfl

/-- Scalar determinant for six independent ordered weights. -/
theorem det_scalar (r s t a b c d e f : R) :
    det !![1, -(r*a), -(r*f); -(s*d), 1, -(s*b); -(t*c), -(t*e), 1] =
      factor r s t (a*d) (b*e) (c*f) (a*b*c + f*e*d) := by
  simp [factor, det_fin_three]
  ring

/-- Scalar factor on each diagonal layer of the upper triangular family. -/
def layerFactor (r s t : R) (A B C D E F : Pair R) (i : Fin 2) :=
  factor r s t (A i i * D i i) (B i i * E i i) (C i i * F i i)
    (A i i * B i i * C i i + F i i * E i i * D i i)

/-- Upper triangular turns with arbitrary off-diagonal entries give the product of
the two layer factors. The diagonal layers may have different invariants. -/
theorem det_triangular_turns (r s t : R) (A B C D E F : Pair R)
    (hA : A 1 0 = 0) (hB : B 1 0 = 0) (hC : C 1 0 = 0)
    (hD : D 1 0 = 0) (hE : E 1 0 = 0) (hF : F 1 0 = 0) :
    (blocks r s t A B C D E F).det =
      layerFactor r s t A B C D E F 0 * layerFactor r s t A B C D E F 1 := by
  have hz : layer r s t A B C D E F 1 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [layer, hA, hB, hC, hD, hE, hF]
  rw [← det_submatrix_equiv_self byState, reindex_layers, hz, det_fromBlocks_zero₂₁]
  simp [layer, det_scalar, layerFactor]

/-- Each scalar turn can be chosen independently. The two equal diagonal layers
then give a square. -/
theorem det_scalar_turns (r s t a b c d e f : R) :
    (blocks r s t (a • 1) (b • 1) (c • 1) (d • 1) (e • 1) (f • 1)).det =
      factor r s t (a*d) (b*e) (c*f) (a*b*c + f*e*d) ^ 2 := by
  rw [det_triangular_turns, sq]
  all_goals simp [layerFactor]


/-! ## Six rays and a scalar straight weight -/

/-- Scalar multipliers on the three axis rows, repeated for the two internal states. -/
def weights (x : Fin 3 → R) :=
  fromBlocks (x 0 • (1 : Pair R)) 0 0
    (fromBlocks (x 1 • (1 : Pair R)) 0 0 (x 2 • (1 : Pair R)))

private theorem weights_add (x y : Fin 3 → R) :
    weights x + weights y = weights (x + y) := by
  simp only [weights, fromBlocks_add, Pi.add_apply, add_smul, add_zero]

private theorem weights_mul (x y : Fin 3 → R) :
    weights x * weights y = weights (x * y) := by
  simp only [weights, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Pi.mul_apply, smul_zero, mul_comm]

theorem det_weights (x : Fin 3 → R) :
    (weights x).det = (x 0 * x 1 * x 2)^2 := by
  simp [weights, det_fromBlocks_zero₂₁, mul_pow, mul_assoc]

/-- Perpendicular transitions with no straight or reversing edges. -/
def turns (A B C D E F : Pair R) :=
  fromBlocks 0 (fromCols A F) (fromRows D C) (fromBlocks 0 B E 0)

private theorem one_sub_weighted (x : Fin 3 → R) (A B C D E F : Pair R) :
    1 - weights x * turns A B C D E F = blocks (x 0) (x 1) (x 2) A B C D E F := by
  rw [sub_eq_add_neg, ← fromBlocks_one]
  simp only [weights, turns, blocks, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, fromBlocks_mul_fromRows, mul_fromCols]
  simp only [Matrix.smul_mul, Matrix.one_mul,
    fromBlocks_neg, fromBlocks_add, fromCols_neg, fromRows_neg, neg_zero]
  rw [← fromBlocks_one, fromBlocks_add]
  simp

/-- The two signs of each axis share their outgoing turn list. The rectangular
determinant identity combines them, also over formal power series. -/
theorem det_combine_rays {n : Type*} [DecidableEq n] [Fintype n] (P Q : Matrix n n R) :
    det (1 - fromBlocks P P Q Q) = det (1 - (P + Q)) := by
  have h : fromBlocks P P Q Q = fromRows P Q * fromCols 1 1 := by
    rw [fromRows_mul_fromCols, Matrix.mul_one, Matrix.mul_one]
  rw [h, det_one_sub_mul_comm, fromCols_mul_fromRows, Matrix.one_mul, Matrix.one_mul]

/-- The six-ray matrix `I - T` in positive/negative order. Each axis carries two
internal states. The diagonal multipliers `d e` encode straight factors, while
`u v` are the two row weights for turns. -/
def rays (d e u v : Fin 3 → R) (A B C D E F : Pair R) :=
  let P := weights u * turns A B C D E F
  let Q := weights v * turns A B C D E F
  fromBlocks (weights d - P) (-P) (-Q) (weights e - Q)

/-- Factoring straight runs and joining opposite rays. The equations `hx hy` give
the run weights without assuming any denominators are invertible. -/
theorem det_rays (d e u v x y : Fin 3 → R) (A B C D E F : Pair R)
    (hx : d * x = u) (hy : e * y = v) :
    (rays d e u v A B C D E F).det =
      (weights d).det * (weights e).det *
        (blocks (x 0 + y 0) (x 1 + y 1) (x 2 + y 2) A B C D E F).det := by
  let P := weights x * turns A B C D E F
  let Q := weights y * turns A B C D E F
  have h : rays d e u v A B C D E F = fromBlocks (weights d) 0 0 (weights e) *
      (1 - fromBlocks P P Q Q) := by
    rw [Matrix.mul_sub, Matrix.mul_one, fromBlocks_multiply]
    simp only [Matrix.zero_mul,
      zero_add, add_zero, P, Q, ← Matrix.mul_assoc, weights_mul, hx, hy, rays, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_combine_rays]
  unfold P Q
  rw [← Matrix.add_mul, weights_add, one_sub_weighted]
  rfl


/-- Signed transitions at straight weight `a`, with `pᵢ = t zᵢ` and `qᵢ = t zᵢ⁻¹`.
The negative-ray sign vector `η` affects only turns. -/
def signedRays (a : R) (p q η : Fin 3 → R) (A B C D E F : Pair R) :=
  rays (1 - a • p) (1 - a • q) p (η * q) A B C D E F

/-- The product of the six straight factors, each repeated twice. -/
def straightDet (a : R) (p q : Fin 3 → R) : R :=
  (∏ i, (1 - a * p i) * (1 - a * q i))^2

/-- The unsigned one-ray series `x y` solve the geometric-series equations. Joining
each pair gives the signed weight `xᵢ + ηᵢ yᵢ` for that axis. -/
theorem det_signedRays (a : R) (p q η x y : Fin 3 → R) (A B C D E F : Pair R)
    (hx : (1 - a • p) * x = p) (hy : (1 - a • q) * y = q) :
    (signedRays a p q η A B C D E F).det =
      straightDet a p q * (blocks ((x + η*y) 0) ((x + η*y) 1) ((x + η*y) 2)
        A B C D E F).det := by
  have hs : (1 - a • q) * (η * y) = η * q := by rw [mul_left_comm, hy]
  rw [signedRays, det_rays _ _ _ _ _ _ _ _ _ _ _ _ hx hs, det_weights, det_weights]
  congr 1
  simp [straightDet, Fin.prod_univ_three]
  ring

/-- Full twelve-by-twelve adjugate-reciprocal determinant, including the straight
factors and allowing a different sign on each of the three negative rays. -/
theorem det_signed_adjugate (a : R) (p q η x y : Fin 3 → R) (A B C : Pair R)
    (hx : (1 - a • p) * x = p) (hy : (1 - a • q) * y = q) :
    (signedRays a p q η A B C A.adjugate B.adjugate C.adjugate).det =
      straightDet a p q * factor ((x + η*y) 0) ((x + η*y) 1) ((x + η*y) 2)
        A.det B.det C.det (A * B * C).trace ^ 2 := by
  rw [det_signedRays _ _ _ _ _ _ _ _ _ _ _ _ hx hy, det_adjugate_turns]

/-- Full twelve-by-twelve determinant for six ordered scalar turns. -/
theorem det_signed_scalar (a : R) (p q η x y : Fin 3 → R) (b c d e f g : R)
    (hx : (1 - a • p) * x = p) (hy : (1 - a • q) * y = q) :
    (signedRays a p q η (b • 1) (c • 1) (d • 1) (e • 1) (f • 1) (g • 1)).det =
      straightDet a p q * factor ((x + η*y) 0) ((x + η*y) 1) ((x + η*y) 2)
        (b*e) (c*f) (d*g) (b*c*d + g*f*e) ^ 2 := by
  rw [det_signedRays _ _ _ _ _ _ _ _ _ _ _ _ hx hy, det_scalar_turns]

/-- Simultaneously changing the internal basis on every ray preserves the determinant.
This includes any block diagonal axis or ray gauge. -/
theorem gauge_invariant {n : Type*} [DecidableEq n] [Fintype n]
    (M G H : Matrix n n R) (h : G * H = 1) :
    (H * M * G).det = M.det := by
  rw [det_mul, det_mul, mul_comm H.det, mul_assoc, mul_comm H.det, ← det_mul, h, det_one, mul_one]

end Turns.Axis
