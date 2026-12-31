import Turns.ReversalRepeatFinTransCalc
import Turns.ReversalRepeatFinTransDiag

/-! # Correctness of direct homogeneous extraction -/

noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans
open MvPolynomial

def factors (g d e b i c : ℕ) : Poly :=
  (c : Poly) * X 3^b * X 1^d * X 2^e * X 0^g * X 6^i

theorem factors_weight (g d e b i c : ℕ) :
    IsWeightedHomogeneous weight (factors g d e b i c) (b+d+2*e+g+i) := by
  have hc := isWeightedHomogeneous_C weight (c : ZMod 3)
  rw [map_natCast] at hc
  have x := isWeightedHomogeneous_X (ZMod 3) weight
  have h1 := ((hc.mul ((x 3).pow b)).mul ((x 1).pow d)).mul ((x 2).pow e)
  have h2 := (h1.mul ((x 0).pow g)).mul ((x 6).pow i)
  simpa [weight,smul_eq_mul,factors,Nat.mul_comm e 2] using h2

theorem move_ev (g d e b i c : ℕ) (v : ℕ × ℕ × ℕ) :
    val (move g d e b i c v) =
      (v.2.2 : Poly) * X 4 ^ v.1 * X 1 ^ v.2.1 * factors g d e b i c := by
  simp only [move,val,term,base,factors,Nat.cast_mul,pow_add]
  ac_rfl

theorem ev_part_aux (g d e b i c : ℕ) (l : List (ℕ × ℕ × ℕ)) :
    ev (l.map (move g d e b i c)) =
      (l.map fun v => (v.2.2 : Poly) * X 4 ^ v.1 * X 1 ^ v.2.1).sum *
        factors g d e b i c := by
  induction l with
  | nil => simp [ev]
  | cons v l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,add_mul,← ih]
    simp only [ev,List.map_cons,List.sum_cons,move_ev]

attribute [local instance] weightedGradedAlgebra
private theorem below {i n : ℕ} {f q : Poly}
    (hq : q.IsWeightedHomogeneous weight i) (hin : ¬i ≤ n) :
    weightedHomogeneousComponent weight n (f * q) = 0 := by
  rw [← weightedDecomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le _ hq hin

theorem negval (q : ℤ) : (((-(q : ZMod 3)).val : ℕ) : Poly) = -C (q : ZMod 3) := by
  rw [← map_natCast (MvPolynomial.C : ZMod 3 →+* Poly), ZMod.natCast_zmod_val, map_neg]

theorem ev_part (w : ℕ) (q : ℤ) (a b r d e g h i c : ℕ) :
    ev (part w (-(q : ZMod 3)).val a b r d e g h i c) =
      weightedHomogeneousComponent weight w
        (eval₂Hom C (substitute q) (Finite.mono a b r d e g h i c)) := by
  have he : eval₂Hom C (substitute q) (Finite.mono a b r d e g h i c) =
      ((1+X 4)^a * (2*(X 4-1))^r * (2*(X 4^2-1)+X 4-X 1)^h) *
        factors g d e b i (c*(-(q:ZMod 3)).val^i) := by
    simp only [Finite.mono,map_mul,map_natCast,map_pow,eval₂Hom_X',factors,
      Nat.cast_mul,Nat.cast_pow,negval]
    simp [substitute,mul_pow]
    ring
  rw [he]
  unfold part
  dsimp only
  split
  next hle =>
    rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (factors_weight _ _ _ _ _ _) hle, Diag.terms_eq,ev_part_aux]
  next hlt =>
    rw [below (factors_weight _ _ _ _ _ _) hlt]
    rfl

end Turns.Reversal.Poles.Secondary.Trans
