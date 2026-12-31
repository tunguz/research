import Turns.ReversalWalkTensorPair

/-!
# Exact compression of six oriented rays to three axes

The first triangular column operation separates the two signs. The second
update has width two, with one column for each internal spin label.
-/

noncomputable section
namespace Turns.ReversalTensor
open Matrix Walk

variable {R : Type*} [CommRing R]

abbrev I₆ := Fin 2 × Fin 3
abbrev Six (R : Type*) := Matrix I₆ I₆ R

/-- Stack three identical identity blocks. -/
def repeatRows : Matrix I₆ (Fin 2) R := Matrix.of (fun i j => (1 : Mat R) i.1 j)

/-- First determinant reduction. The two diagonal matrices P and Q commute. -/
theorem signs (P Q E G : Six R) (h : IsUnit P.det) (hc : P*Q = Q*P) :
    (fromBlocks (P-E) (-E) (-G) (Q-G)).det = (P*Q - (P*G + Q*E)).det := by
  let _ := invertibleOfIsUnitDet P h
  have hf : P*Q*⅟P = Q := by rw [hc, mul_assoc, mul_invOf_self, mul_one]
  have he : fromBlocks (P-E) (-E) (-G) (Q-G) *
      (fromBlocks 1 0 (-1) 1 : Matrix (I₆ ⊕ I₆) (I₆ ⊕ I₆) R) =
      fromBlocks P (-E) (-Q) (Q-G) := by
    rw [fromBlocks_multiply]
    simp only [mul_one, mul_zero, mul_neg, neg_neg, zero_add, sub_add_cancel]
    congr 1
    abel
  apply_fun Matrix.det at he
  rw [det_mul, det_fromBlocks_zero₁₂, det_one, one_mul, mul_one, det_fromBlocks₁₁ P,
    ← det_mul] at he
  rw [he, mul_sub, mul_sub, neg_mul, mul_neg, neg_mul, neg_neg,
    ← mul_assoc, ← mul_assoc, hf]
  congr 1
  abel

private theorem collapse (y : Fin 3 → Mat R) :
    (repeatRowsᵀ * blockDiagonal y * repeatRows) = ∑ i, y i := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [repeatRows, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply',
      Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Second reduction, expressed using incidence matrices. -/
theorem axes (A B K : Mat R) (x : R) (Z : Fin 3 → R)
    (h : ∀ i, IsUnit (L K (A-B) x (Z i)).det) :
    (blockDiagonal (fun i => L K (A-B) x (Z i)) -
       blockDiagonal (fun i => W K x (Z i)) * (repeatRows * B * repeatRowsᵀ)).det =
      tensor (fun i => (L K (A-B) x (Z i)).det) (fun i => corrected K A B x (Z i)) Z
        B.det (V K x).det := by
  let y (i : Fin 3) := Y K (A-B) x (Z i)
  have he : blockDiagonal (fun i => L K (A-B) x (Z i)) * blockDiagonal y =
      blockDiagonal (fun i => W K x (Z i)) := by
    rw [← blockDiagonal_mul]
    congr 1
    exact funext fun i => L_mul_Y _ _ _ _ (h i)
  rw [← det_update _ _ _ _ _ h, ← det_blockDiagonal]
  change _ = _ * (1 - (∑ i, y i) * B).det
  rw [← collapse y, Matrix.mul_assoc (repeatRowsᵀ * _) _ B, Matrix.mul_assoc repeatRowsᵀ,
    det_one_sub_mul_comm, ← det_mul, mul_sub, mul_one, ← he]
  simp only [Matrix.mul_assoc]

def plane (P : Fin 3 → R) : Six R := blockDiagonal (fun i => P i • (1 : Mat R))
def direct (K : Mat R) (P : Fin 3 → R) :=
    blockDiagonal (fun i => 1 - P i • K)
def middle (B C : Mat R) : Six R :=
    blockDiagonal (fun _ : Fin 3 => C-B) + repeatRows * B * repeatRowsᵀ
def signed (A B C : Mat R) (p q : Fin 3 → R) :=
  let K := A-C
  let E := plane p * middle B C
  let G := plane q * middle B C
  fromBlocks (direct K p-E) (-E) (-G) (direct K q-G)

/-- The straight parts on the two signs commute. -/
private theorem direct_comm (K : Mat R) (p q : Fin 3 → R) :
    direct K p * direct K q = direct K q * direct K p := by
  unfold direct
  rw [← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1
  funext i
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (q i) (p i)]
  abel

private theorem W_eq (K : Mat R) (p q : Fin 3 → R) (x : R) (hpq : ∀ j, p j*q j = x) :
    direct K p * plane q + direct K q * plane p =
    blockDiagonal (fun i => W K x ((p+q) i)) := by
  unfold direct plane
  rw [← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add]
  congr 1
  funext i
  simp only [Pi.add_apply, W, sub_mul, one_mul, Matrix.mul_smul,
    mul_one, smul_smul, mul_comm (q i) (p i), hpq, two_mul, add_smul]
  abel

private theorem L_eq (A B C : Mat R) (p q : Fin 3 → R) (x : R) (hpq : ∀ j, p j*q j = x) :
    direct (A-C) p * direct (A-C) q -
      blockDiagonal (fun i => W (A-C) x ((p+q) i)) * blockDiagonal (fun _ : Fin 3 => C-B) =
    blockDiagonal (fun i => L (A-C) (A-B) x ((p+q) i)) := by
  unfold direct
  rw [← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_sub]
  congr 1
  funext i
  have hu : A-B = (A-C) + (C-B) := by abel
  rw [hu]
  suffices aux : ∀ K T : Mat R, (1-p i • K)*(1-q i • K)-W K x ((p+q) i)*T =
      L K (K+T) x ((p+q) i) from aux (A-C) (C-B)
  intro K T
  simp only [L, mul_add, ← sub_sub]
  congr 1
  simp only [Pi.add_apply, V, W, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm (q i) (p i), hpq]
  simp only [two_mul, add_smul]
  abel

theorem signed_det (A B C : Mat R) (p q : Fin 3 → R) (x : R)
    (hpq : ∀ j, p j*q j = x) (hp : IsUnit (direct (A-C) p).det)
    (hl : ∀ i, IsUnit (L (A-C) (A-B) x ((p+q) i)).det) :
    (signed A B C p q).det = invariantTensor (Reversal.coords A B C) x (p+q) := by
  dsimp only [signed]
  rw [signs _ _ _ _ hp (direct_comm _ _ _), ← mul_assoc, ← mul_assoc,
    ← add_mul, W_eq _ _ _ _ hpq, middle, mul_add, ← sub_sub, L_eq _ _ _ _ _ _ hpq,
    ← tensor_coords]
  exact axes _ _ _ _ _ hl

end Turns.ReversalTensor
