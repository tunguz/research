import Turns.ReversalWalkTensorBlock
import Turns.LogDet

/-!
# From the walk symbol to its invariant tensor

The weight of a ray includes a single power of the high-temperature
variable. Positive and negative weights on one axis multiply to its
square. Matrix and invariant formulations of the tensor represent the
actual walk determinant in the cubic Laurent ring.
-/

noncomputable section
namespace Turns.ReversalTensor
open Matrix Walk PowerSeries

variable {R : Type*} [CommRing R]

def reorder : I₆ ⊕ I₆ ≃ State where
  toFun := Sum.elim (fun i => ((i.2, true), i.1)) (fun i => ((i.2, false), i.1))
  invFun i := if i.1.2 then Sum.inl (i.2, i.1.1) else Sum.inr (i.2, i.1.1)
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨⟨i,b⟩,k⟩; cases b <;> rfl

private theorem repeat_entry (B : Mat R) (i j : I₆) :
    (repeatRows * B * repeatRowsᵀ : Six R) i j = B i.1 j.1 := by
  simp [repeatRows, Matrix.mul_apply, Matrix.one_apply]

private theorem middle_entry (B C : Mat R) (i j : I₆) :
    middle B C i j = if i.2 = j.2 then C i.1 j.1 else B i.1 j.1 := by
  by_cases h : i.2 = j.2 <;> simp [middle, repeat_entry, blockDiagonal_apply, h]

private theorem plane_middle_entry (p : Fin 3 → R) (B C : Mat R) (i j : I₆) :
    (plane p * middle B C) i j = p i.2 * (if i.2 = j.2 then C i.1 j.1 else B i.1 j.1) := by
  rcases i with ⟨k,a⟩
  rw [← middle_entry, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [plane, blockDiagonal_apply', ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite,
    mul_one, mul_zero]

private theorem direct_entry (p : Fin 3 → R) (A B C : Mat R) (i j : I₆) :
    (direct (A-C) p - plane p * middle B C) i j =
      (if i=j then 1 else 0) - p i.2 * (if i.2 = j.2 then A i.1 j.1 else B i.1 j.1) := by
  rw [Matrix.sub_apply, plane_middle_entry, direct, blockDiagonal_apply]
  by_cases h : i.2 = j.2 <;> by_cases hk : i.1 = j.1 <;>
    simp [h, hk, Prod.ext_iff] <;> ring

private theorem signed_entry (A B C : Mat R) (p q : Fin 3 → R) (i j : I₆ ⊕ I₆) :
    signed A B C p q i j =
      (if reorder i = reorder j then 1 else 0) -
        (if (reorder i).1.2 then p (reorder i).1.1 else q (reorder i).1.1) *
        rule A C (fun _ _ => B) (reorder i).1 (reorder j).1 (reorder i).2 (reorder j).2 := by
  rcases i with (i|i) <;> rcases j with (j|j) <;>
    simp only [signed, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, direct_entry, Matrix.neg_apply, plane_middle_entry] <;>
    by_cases h : i.2 = j.2 <;> simp [reorder, rule, rev, Prod.ext_iff, h]

def scalar : R →+* (Laurent R)⟦X⟧ := C.comp AddMonoidAlgebra.singleZeroRingHom

def weight (b : Bool) (i : Fin 3) : (Laurent R)⟦X⟧ :=
  X * C (AddMonoidAlgebra.single (Walk.step (i,b)) 1)

theorem weight_mul (i : Fin 3) :
    weight true i * weight false i = (X : (Laurent R)⟦X⟧)^2 := by
  have hs : Walk.step (i,true) + Walk.step (i,false) = 0 := by
    ext j
    by_cases h : j = i <;> simp [Walk.step, h]
  rw [weight, weight, mul_mul_mul_comm, ← map_mul, AddMonoidAlgebra.single_mul_single,
    hs, one_mul, ← AddMonoidAlgebra.one_def, map_one, mul_one, sq]

private theorem weight_entry (u : Ray) (a : R) :
    X * C (AddMonoidAlgebra.single (Walk.step u) a) =
      (if u.2 then weight true u.1 else weight false u.1) * scalar a := by
  rcases u with ⟨i,b⟩
  cases b <;>
    change X * C (AddMonoidAlgebra.single _ a) =
      (X * C (AddMonoidAlgebra.single _ 1)) * C (AddMonoidAlgebra.single 0 a) <;>
    rw [mul_assoc, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

private theorem rule_map (φ : R →+* (Laurent R)⟦X⟧)
    (A B C : Mat R) (u v : Ray) (i j : Fin 2) :
    φ (rule A C (fun _ _ => B) u v i j) =
    rule (φ.mapMatrix A) (φ.mapMatrix C) (fun _ _ => φ.mapMatrix B) u v i j := by
  unfold rule
  split_ifs <;> rfl

theorem det_signed (A B D : Mat R) :
    LogDet.detSeries (symbol (rule A D fun _ _ => B)) =
    (signed (scalar.mapMatrix A) (scalar.mapMatrix B) (scalar.mapMatrix D)
      (weight true) (weight false)).det := by
  rw [LogDet.detSeries, ← det_submatrix_equiv_self reorder]
  congr 1
  ext i j : 1
  rw [signed_entry, submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, symbol, of_apply, smul_eq_mul, weight_entry, rule_map scalar]

theorem weight0 (b : Bool) (i : Fin 3) :
    constantCoeff (weight b i : (Laurent R)⟦X⟧) = 0 := by simp [weight]

private theorem unit_direct (K : Mat ((Laurent R)⟦X⟧)) :
    IsUnit (direct K (weight true)).det := by
  rw [direct, det_blockDiagonal, IsUnit.prod_univ_iff]
  intro i
  rw [isUnit_iff_constantCoeff, RingHom.map_det, map_sub, map_one]
  have h : constantCoeff.mapMatrix (weight (R:=R) true i • K) = (0 : Mat (Laurent R)) := by
    ext j k
    simp [weight0]
  rw [h, sub_zero, det_one]
  exact isUnit_one

private theorem unit_L (K U : Mat ((Laurent R)⟦X⟧)) (i : Fin 3) :
    IsUnit (L K U (X^2) ((weight (R:=R) true+weight (R:=R) false) i)).det := by
  rw [detL, isUnit_iff_constantCoeff]
  simp [factor, weight0]

theorem coords_map {S : Type*} [CommRing S] (φ : R →+* S) (A B D : Mat R) :
    Reversal.coords (φ.mapMatrix A) (φ.mapMatrix B) (φ.mapMatrix D) =
      φ ∘ Reversal.coords A B D := by
  funext i
  fin_cases i <;> simp [Reversal.coords, RingHom.map_det, trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The invariant formula at all orders, using the original cubic Laurent variables. -/
def series (r : Fin 9 → R) : (Laurent R)⟦X⟧ :=
  invariantTensor (scalar ∘ r) (X^2) (weight true + weight false)

set_option maxHeartbeats 1500000 in
theorem detSeries (A B D : Mat R) :
    LogDet.detSeries (symbol (rule A D fun _ _ => B)) = series (Reversal.coords A B D) := by
  refine (det_signed A B D).trans ?_
  refine (signed_det _ _ _ _ _ _ weight_mul (unit_direct _) (unit_L _ _)).trans ?_
  rw [coords_map, series]

end Turns.ReversalTensor
