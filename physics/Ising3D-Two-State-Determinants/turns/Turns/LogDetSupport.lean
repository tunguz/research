import Turns.Walk
import Turns.LogDet
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq

/-! # Laurent support of the walk determinant

A degree-`n` term of `det(I - X D T)` comes from a principal minor on `n` distinct
states. The Laurent exponent is the sum of their displacements. For two states
on each signed coordinate ray this gives the support bounds of `circuits.md`,
including the parity constraint, without any restriction on the turn blocks.
-/

open PowerSeries

noncomputable section

namespace Turns.LogDet

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]

theorem detSeries_eq_charpolyRev (M : Matrix ι ι R) :
    detSeries M = (M.charpolyRev : R⟦X⟧) := by
  rw [detSeries, Matrix.charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply,
    RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite]
  exact mul_comm _ _

/-- The coefficient of degree `n` is the sum of principal minors of `-M` of size `n`. -/
theorem coeff_detSeries_minors (M : Matrix ι ι R) (n : ℕ) :
    coeff n (detSeries M) = ∑ s ∈ Finset.univ.powersetCard n,
      ((-M).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  rw [detSeries_eq_charpolyRev, Polynomial.coeff_coe,
    ← Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Matrix.charpolyRev,
    Matrix.map_neg Polynomial.C (map_neg Polynomial.C), smul_neg, sub_eq_add_neg]

open AddMonoidAlgebra

variable {G : Type*} [AddCommMonoid G]

/-- Multiply row `i` by the monomial of exponent `u i`. -/
def phased (u : ι → G) (M : Matrix ι ι R) : Matrix ι ι (AddMonoidAlgebra R G) :=
  Matrix.of fun i j => single (u i) (M i j)

theorem det_phased (u : ι → G) (M : Matrix ι ι R) :
    (phased u M).det = single (∑ i, u i) M.det := by
  have h : phased u M = Matrix.of fun i j => single (u i) 1 *
      (singleZeroRingHom.mapMatrix M) i j := by
    apply Matrix.ext
    intro i j
    change single (u i) (M i j) = single (u i) 1 * single 0 (M i j)
    rw [single_mul_single, add_zero, one_mul]
  rw [h, Matrix.det_mul_column, prod_single, ← RingHom.map_det]
  change single _ _ * single 0 M.det = _
  simp [single_mul_single]

/-- Each principal minor carries a single monomial, with exponent the sum of its steps. -/
theorem coeff_detSeries_phased (u : ι → G) (M : Matrix ι ι R) (n : ℕ) :
    PowerSeries.coeff n (detSeries (phased u M)) =
      ∑ s ∈ Finset.univ.powersetCard n, single (∑ i ∈ s, u i)
        ((-M).submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  rw [coeff_detSeries_minors]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_coe_sort s u, ← det_phased]
  congr 1
  apply Matrix.ext
  intro i j
  simp [phased, single_neg]

/-- Every exponent that survives cancellation is witnessed by a subset of states. -/
theorem detSeries_support (u : ι → G) (M : Matrix ι ι R) (n : ℕ) (g : G)
    (P : PowerSeries (AddMonoidAlgebra R G)) (he : P = detSeries (phased u M))
    (h : (PowerSeries.coeff n P).coeff g ≠ 0) :
    ∃ s : Finset ι, s.card = n ∧ ∑ i ∈ s, u i = g := by
  classical
  rw [he, coeff_detSeries_phased, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨s, (Finset.mem_powersetCard.mp hs).2, ?_⟩
  by_contra hn
  exact hne (by simp [hn, coeff_single])

end Turns.LogDet

namespace Turns.Walk

/-- Only two internal states can contribute along a fixed signed ray. -/
private theorem subset_ray_count (s : Finset State) (u : Ray) :
    (∑ i ∈ s, if i.1 = u then (1 : ℤ) else 0) ≤ 2 := by
  calc
    _ ≤ ∑ i : State, if i.1 = u then (1 : ℤ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; split <;> decide)
    _ = 2 := by rw [Fintype.sum_prod_type]; simp

/-- Each selected state changes the coordinate sum by one modulo two. -/
theorem subset_geometry (s : Finset State) :
    s.card ≤ 12 ∧
    (∀ j, -2 ≤ (∑ i ∈ s, step i.1) j ∧ (∑ i ∈ s, step i.1) j ≤ 2) ∧
    (s.card : ℤ) ≡ (∑ j, (∑ i ∈ s, step i.1) j) [ZMOD 2] := by
  refine ⟨(Finset.card_le_univ s).trans (by decide), ?_, ?_⟩
  · intro j
    rw [Finset.sum_apply]
    constructor
    · rw [neg_le, ← Finset.sum_neg_distrib]
      refine le_trans (Finset.sum_le_sum ?_) (subset_ray_count s (j, false))
      intro i hi
      clear hi
      revert i j
      decide +kernel
    · refine le_trans (Finset.sum_le_sum ?_) (subset_ray_count s (j, true))
      intro i hi
      clear hi
      revert i j
      decide +kernel
  · induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm,
        Finset.sum_insert hi]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      refine Int.ModEq.add ?_ ih
      clear hi
      revert i
      decide +kernel

variable {R : Type*} [CommRing R]

/-- Degree, displacement and parity constraints for a nonzero coefficient. -/
theorem detSeries_support (T : Blocks R) (n : ℕ) (g : Site)
    (h : (coeff n (LogDet.detSeries (symbol T))).coeff g ≠ 0) :
    n ≤ 12 ∧ (∀ j, -2 ≤ g j ∧ g j ≤ 2) ∧ (n : ℤ) ≡ (∑ j, g j) [ZMOD 2] := by
  generalize he : LogDet.detSeries (symbol T) = P at h
  obtain ⟨s, hsn, hsg⟩ := LogDet.detSeries_support (fun i : State => step i.1)
    (Matrix.of fun i j : State => T i.1 j.1 i.2 j.2) n g P he.symm h
  rw [← hsn, ← hsg]
  exact subset_geometry s

end Turns.Walk

end
