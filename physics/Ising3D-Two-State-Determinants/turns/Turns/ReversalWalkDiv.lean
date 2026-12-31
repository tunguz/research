import Turns.ReversalWalkInvariant
import Turns.ReversalWalkGram
import Turns.CycleRowDivided
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Pullback in the nine coordinates detects divisibility by three

The twelve generic entries are evaluated in the algebraic closure of
the ternary field. This realizes every assignment of the nine coordinates.
It permits descent of the divided row from an ordinary trace congruence.
-/
noncomputable section
namespace Turns.Reversal
open Walk MvPolynomial

theorem map_ext_of_coords (K : Type*) [Field K] [IsAlgClosed K] (h₂ : (2 : K) ≠ 0)
    (f g : Poly)
    (h : ∀ A B C : Mat K, eval₂ (Int.castRingHom K) (coords A B C) f =
      eval₂ (Int.castRingHom K) (coords A B C) g) :
    map (Int.castRingHom K) f = map (Int.castRingHom K) g := by
  apply MvPolynomial.funext
  intro v
  obtain ⟨A,B,C,rfl⟩ := coords_surjective h₂ v
  rw [eval_map, eval_map, h]

theorem int_ext_of_coords (f g : Poly)
    (h : ∀ A B C : Mat (AlgebraicClosure ℚ),
      eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) (coords A B C) f =
      eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) (coords A B C) g) : f = g := by
  apply map_injective (Int.castRingHom (AlgebraicClosure ℚ)) Int.cast_injective
  exact map_ext_of_coords _ (by norm_num) f g h

theorem dvd_iff_map {σ : Type*} (K : Type*) [CommRing K] [CharP K 3]
    (f : MvPolynomial σ ℤ) :
    (3 : MvPolynomial σ ℤ) ∣ f ↔ map (Int.castRingHom K) f = 0 := by
  have hr (a : ℤ) : Int.castRingHom K a = 0 ↔ (3 : ℤ) ∣ a := by
    simpa using CharP.intCast_eq_zero_iff K 3 a
  simpa using C_dvd_iff_map_hom_eq_zero (Int.castRingHom K) 3 hr f

theorem dvd_of_gen (f : Poly)
    (h : (3 : Generic) ∣ eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) f) :
    (3 : Poly) ∣ f := by
  let K := AlgebraicClosure (ZMod 3)
  rw [dvd_iff_map K, ← map_zero (map (Int.castRingHom K) (σ := Fin 9))]
  have h₂ : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap (ZMod 3) K)
      (algebraMap (ZMod 3) K).injective).mpr (by decide : (2 : ZMod 3) ≠ 0)
  apply map_ext_of_coords K h₂
  intro A B C
  have hm := map_dvd (subst A B C) h
  have h₃ : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [eval_coords_map, gen_map, gen_map, gen_map, map_ofNat, h₃, zero_dvd_iff] at hm
  rw [eval₂_zero]
  exact hm

theorem divided : (3 : Poly) ∣ T 18 - T 6 ^ 3 := by
  apply dvd_of_gen
  have h := CycleRow.six_divided CycleRow.polynomialLift CycleRow.polynomialLift_congruent _
    (moment_eq (gen 0) (gen 1) (gen 2) 18) (moment_eq (gen 0) (gen 1) (gen 2) 6)
  rw [eval₂_sub, eval₂_pow]
  obtain ⟨s, hs⟩ := h
  generalize eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) (T 18) - eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) (T 6) ^ 3 = a at *
  refine ⟨a - s, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (3 : Generic) ≠ 0)
  linear_combination -hs


/-- The integral polynomial introduced before reduction of the order-18 row. -/
def U : Poly := Classical.choose divided

theorem U_eq : T 18 - T 6 ^ 3 = 3 * U := Classical.choose_spec divided

end Turns.Reversal
