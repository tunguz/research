import Turns.ReversalWalkTransferMatrix
import Turns.ReversalWalkDiv
import Turns.ReversalPolesInputs

/-!
# From the packed trace recurrence to the integral invariant polynomials

The basis used by the suffix recurrence stores the trace of the reversed
word. Before closing the walk we discard its final, asymmetric component.
To justify this over all commutative rings, we compare the generic triple
and its transpose in a polynomial domain, then descend along the surjective
coordinate map in characteristic zero. No division of the residue data is
used, including at orders divisible by three.
-/
noncomputable section
namespace Turns.Reversal.Packed
open Walk ReversalMixed.Walks MvPolynomial Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

def fromNine (x : Fin 9 → R) : Inputs R :=
  ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8⟩

theorem map_newSuffix (φ : R →+* S) (p : Inputs R) (n d i : ℕ) :
    mapVec φ (newSuffix p n d i) = newSuffix (mapInputs φ p) n d i := by
  induction n generalizing d i with
  | zero =>
    rw [newSuffix,newSuffix]
    split
    · rw [map_next]
      simp [mapVec,ReversalMixed.Walks.one,ReversalMixed.Walks.zero]
    · simp [mapVec,ReversalMixed.Walks.zero]
  | succ n ih =>
    rw [newSuffix,newSuffix]
    split
    · simp [mapVec,ReversalMixed.Walks.zero]
    · simp only [map_next,ih]

theorem map_newRoot (φ : R →+* S) (p : Inputs R) (n : ℕ) :
    mapVec φ (newRoot p n) = newRoot (mapInputs φ p) n := map_newSuffix φ p _ _ _

def value (p : Inputs R) (n : ℕ) : R := close p (newRoot p n)

theorem map_value (φ : R →+* S) (p : Inputs R) (n : ℕ) :
    φ (value p n) = value (mapInputs φ p) n := by
  have h (v : Vec R) : φ (close p v) = close (mapInputs φ p) (mapVec φ v) := by
    simp only [close,mapInputs,mapVec,map_add,map_mul]
  rw [value,value,h,map_newRoot]

theorem matrix_trace_general (A B D : Mat R) (v : Vec R) :
    (matrix A B D v).trace =
      close (inputs A B D) v + v.q * (Aᵀ * Bᵀ * Dᵀ).trace := by
  rw [← transpose_mul, ← transpose_mul, trace_transpose]
  simp only [matrix,small,mul_add,Matrix.mul_smul,mul_one,Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.trace_mul_comm B A,
    Matrix.trace_mul_comm D A, Matrix.trace_mul_comm D B, close, inputs]
  norm_num
  ring

theorem traced (A B D : Mat R) {n : ℕ} (hn : 0 < n) (hb : 2*n ≤ 30) :
    value (inputs A B D) n + (newRoot (inputs A B D) n).q * (Aᵀ * Bᵀ * Dᵀ).trace =
      eval₂ (Int.castRingHom R) (coords A B D) (T (2*n)) := by
  rw [value, ← matrix_trace_general, matrix_newRoot _ _ _ n hn hb, rooted_eq]

private theorem q_of_diff [IsDomain R] (A B D : Mat R)
    (hd : (A * B * D).trace ≠ (Aᵀ * Bᵀ * Dᵀ).trace) {n : ℕ} (hn : 0 < n) (hb : 2*n ≤ 30) :
    (newRoot (inputs A B D) n).q = 0 := by
  have h := traced A B D hn hb
  have ht := traced Aᵀ Bᵀ Dᵀ hn hb
  have hi : inputs Aᵀ Bᵀ Dᵀ = inputs A B D :=
    congrArg fromNine (coords_transpose A B D)
  rw [hi, coords_transpose, transpose_transpose, transpose_transpose, transpose_transpose] at ht
  exact (mul_eq_mul_left_iff.mp (add_left_cancel (ht.trans h.symm))).resolve_left hd

theorem generic_q {n : ℕ} (hn : 0 < n) (hb : 2*n ≤ 30) :
    (newRoot (inputs (gen 0) (gen 1) (gen 2)) n).q = 0 :=
  q_of_diff _ _ _ trace_diff hn hb

theorem value_eq (A B D : Mat R) {n : ℕ} (hn : 0 < n) (hb : 2*n ≤ 30) :
    value (inputs A B D) n = eval₂ (Int.castRingHom R) (coords A B D) (T (2*n)) := by
  have h := traced (gen 0) (gen 1) (gen 2) hn hb
  rw [generic_q hn hb, zero_mul, add_zero] at h
  have hspec := congrArg (subst A B D) h
  have hi : mapInputs (subst A B D) (inputs (gen 0) (gen 1) (gen 2)) = inputs A B D := by
    have e := coords_map (subst A B D) (gen 0) (gen 1) (gen 2)
    rw [gen_map, gen_map, gen_map] at e
    exact congrArg fromNine e
  rw [map_value, hi, eval_coords_map, gen_map, gen_map, gen_map] at hspec
  exact hspec

theorem integral_value {n : ℕ} (hn : 0 < n) (hb : 2*n ≤ 30) :
    value (fromNine (X : Fin 9 → Poly)) n = T (2*n) := by
  apply int_ext_of_coords
  intro A B D
  let φ := eval₂Hom (Int.castRingHom (AlgebraicClosure ℚ)) (coords A B D)
  have hi : mapInputs φ (fromNine X) = inputs A B D := by
    simp [mapInputs,fromNine,φ,coords,inputs]
  change φ _ = _
  rw [map_value, hi, value_eq _ _ _ hn hb]

theorem transferred (x : Fin 8 → R) {n : ℕ} (hn : 0 < n) (hb : 2*n ≤ 30) :
    close (inputsX x) (newRoot (inputsX x) n) =
      eval₂ (Int.castRingHom R) x (Poles.reduced (2*n)) := by
  let φ := eval₂Hom (Int.castRingHom R) x
  let ψ : Poly →+* Poles.ZPoly := eval₂Hom MvPolynomial.C Poles.insert
  have hi : mapInputs (φ.comp ψ) (fromNine X) = inputsX x := by
    simp [mapInputs,fromNine,inputsX,φ,ψ,Poles.insert]
  change value (inputsX x) n = (φ.comp ψ) (T (2*n))
  rw [← integral_value hn hb, map_value, hi]

end Turns.Reversal.Packed
