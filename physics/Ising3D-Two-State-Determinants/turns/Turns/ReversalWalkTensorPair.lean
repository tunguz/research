import Turns.ReversalWalkTensor
import Mathlib.Tactic.NoncommRing

/-!
# Evaluation of the second determinant update

The resolvents Y need no invertibility assumptions on W, V or B. Only
the determinants of L are inverted. For power series these have constant
coefficient one. The pair identity follows by multiplying on opposite
sides, so it also works over rings with zero divisors.
-/
noncomputable section

namespace Turns.ReversalTensor
open Matrix Walk
variable {R : Type*} [CommRing R]

def Y (K U : Mat R) (x z : R) := (L K U x z)⁻¹ * W K x z

theorem L_mul_Y (K U : Mat R) (x z : R) (h : IsUnit (L K U x z).det) :
    L K U x z * Y K U x z = W K x z := by
  rw [Y, ← mul_assoc, mul_nonsing_inv _ h, one_mul]

private theorem commW (K : Mat R) (x z : R) :
    V K x * W K x z = W K x z * V K x := by
  simp only [V, W, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    one_mul, mul_one, mul_assoc, smul_smul, mul_comm]
  abel

private theorem swapDet (U : Mat R) (K : Mat R) (x z : R) :
    (V K x - U * W K x z).det = (L K U x z).det := by
  have calcDet (A B : Mat R) :
      (A-B).det = A.det + B.det - A.trace*B.trace + (A*B).trace := by
    simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [L, calcDet, calcDet, det_mul_comm U, trace_mul_comm U,
    ← mul_assoc, trace_mul_comm _ (W _ _ _), ← mul_assoc, ← commW, mul_assoc]

private theorem swapY (K U : Mat R) (x z : R) (h : IsUnit (L K U x z).det) :
    Y K U x z * (V K x - U * W K x z) = W K x z := by
  have h₁ : W K x z * (V K x - U * W K x z) = L K U x z * W K x z := by
    rw [L, mul_sub, sub_mul, commW, mul_assoc]
  rw [Y, mul_assoc, h₁, ← mul_assoc, nonsing_inv_mul _ h, one_mul]

theorem pair (K U : Mat R) (x z w : R)
    (hz : IsUnit (L K U x z).det) (hw : IsUnit (L K U x w).det) :
    (L K U x z).det * (Y K U x z - Y K U x w).det * (L K U x w).det =
      (z-w)^2 * (V K x).det := by
  have he :
      L K U x z * (Y K U x z - Y K U x w) * (V K x - U * W K x w) =
        (z-w) • V K x := by
    rw [mul_sub (L K U x z), L_mul_Y K U x z hz, sub_mul, mul_assoc (L K U x z) (Y K U x w),
      swapY K U x w hw, mul_sub, L, sub_mul, commW, mul_assoc (W K x z)]
    simp only [W, sub_mul, Matrix.smul_mul, one_mul, sub_smul]
    abel
  apply_fun Matrix.det at he
  simpa only [det_mul (L K U x z * _) _, det_mul (L K U x z) _, swapDet,
    det_smul, Fintype.card_fin] using he

theorem single (A B K : Mat R) (x z : R) (h : IsUnit (L K (A-B) x z).det) :
    (L K (A-B) x z).det * (1 - Y K (A-B) x z * B).det = (L K A x z).det := by
  rw [← det_mul, mul_sub, mul_one, ← mul_assoc, L_mul_Y _ _ _ _ h, L, L, mul_sub]
  congr 1
  abel

private theorem triple (U V W B : Mat R) :
    (1 - (U + V + W) * B).det =
      (1 - U*B).det + (1 - V*B).det + (1 - W*B).det - 2 +
      B.det*(2*(U.det + V.det + W.det) -
        ((U-V).det + (V-W).det + (W-U).det)) := by
  have h (A : Mat R) : (1-A).det = 1 - A.trace + A.det := by
    simp [det_fin_two, trace_fin_two]
    ring
  simp only [h, det_mul]
  simp only [add_mul, trace_add]
  simp only [det_fin_two, Matrix.add_apply, Matrix.sub_apply]
  ring

variable (A B K : Mat R) (x : R) (Z : Fin 3 → R)

set_option maxHeartbeats 1400000 in
theorem det_update (h : ∀ i, IsUnit (L K (A-B) x (Z i)).det) :
    (∏ i, (L K (A-B) x (Z i)).det) *
      (1 - (∑ i, Y K (A-B) x (Z i)) * B).det =
    tensor (fun i => (L K (A-B) x (Z i)).det)
      (fun i => corrected K A B x (Z i)) Z B.det (V K x).det := by
  let f i := (L K (A-B) x (Z i)).det
  let y i := Y K (A-B) x (Z i)
  have hh (i : Fin 3) : corrected K A B x (Z i) =
      f i * (1-y i*B).det + 2 * B.det * (f i * (y i).det) := by
    unfold f y corrected
    rw [single _ _ _ _ _ (h i), ← det_mul (L _ _ _ _) (Y _ _ _ _), L_mul_Y _ _ _ _ (h i)]
  have hp (i j : Fin 3) : (Z i - Z j)^2 * (V K x).det =
      f i * (y i - y j).det * f j :=
    (pair K (A-B) x (Z i) (Z j) (h i) (h j)).symm
  change (∏ i, f i) * (1 - (∑ i, y i) * B).det =
    tensor f (fun i => corrected K A B x (Z i)) Z B.det (V K x).det
  simp only [tensor, Fin.sum_univ_three, Fin.prod_univ_three, triple, hh]
  linear_combination B.det * f 2 * hp 0 1 + B.det * f 0 * hp 1 2 + B.det * f 1 * hp 2 0

end Turns.ReversalTensor
