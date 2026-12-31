import Turns.ReversalSharedLocal
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Relating the finite Hensel diagnostic to the actual moment polynomials

The kernel checks the arithmetic and polynomial identities below. The
following interpretation uses the usual Newton argument over the 3-adics.

Write F for the five polynomials and J for their Jacobian. At the stated
point the residual valuation is at least 11 and v₃(det J) = 5. Whenever
the residual valuation is at least m > 10, the adjugate formula gives
a Newton correction of valuation at least m − 5. The next residual has
valuation at least 2(m − 5) > m by the integral Taylor expansion. The
Jacobian determinant changes by a multiple of 3⁶, so its valuation stays
equal to five. Hence the points converge to a zero congruent to the
sample modulo 3⁶.

At this zero z has valuation one, E and Y are units and Y ≡ 1 mod 3.
Take s² = z²Y and Q = walkValue(z,E,R,I,0) / s⁴. The amplitude check
makes Q a unit, and residual_eq gives the required moment matches up
through degree fourteen. This rules out a strategy based only on those
local rows and the condition Q ∈ ℚ₃. The stronger global condition Q ∈ ℚ
is not addressed by this diagnostic.
-/
noncomputable section
namespace Turns.Reversal.Shared.LocalSample
open Ux (Mon)

variable {R : Type*} [CommRing R]

private theorem checked {k : ℕ} (hk : k ≤ 5) : Packing.Entry k := by
  rcases k with _|_|k
  · exact Packing.Entry.of_cleared (by decide) (table_four _ _ _ _ _)
  · exact Packing.Entry.of_cleared (by decide) (table_six _ _ _ _ _)
  · exact Packing.short_entries (by omega) hk

private theorem power_bounds (k : ℕ) (hk : k ≤ 5) (m : Mon) (hm : m ∈ Ub.raw k) :
    off k ≤ zdeg k m ∧ 4 ≤ Edeg k m := by
  have he := List.all_eq_true.mp no_truncation k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp he m hm)

def walkValue (z E r i : R) (k : ℕ) :=
  val 1 z (E^2*z^3*r) (E*z) (E^2*z^5*i+2*(E*z)*(E^2*z^3*r)) (2*k+4)

theorem value_eq (z E r i y : R) (k : ℕ) (hk : k ≤ 5) :
    E^4*z^(off k) * ((Ub.raw k).map (atTerm z E r i y ∘ lhs k)).sum =
      walkValue z E r i k := by
  rw [walkValue, (checked hk).row (by omega), ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  obtain ⟨hz,he⟩ := power_bounds k hk m hm
  simp only [Function.comp_apply, atTerm, lhs, pow_zero, mul_one, mul_pow]
  calc
    _ = (m.c:R) * z^(off k + (zdeg k m - off k)) *
        E^(4 + (Edeg k m - 4)) * r^m.r * i^m.i := by rw [pow_add,pow_add]; ring
    _ = _ := by
      rw [Nat.add_sub_of_le hz, Nat.add_sub_of_le he]
      simp only [zdeg, Edeg, pow_add, pow_mul]
      ring

private theorem rhs_eq (z E r i y : R) (k : ℕ) :
    ((Ub.raw 0).map (atTerm z E r i y ∘ rhs k)).sum =
      - (Residue.pressure (2*k+4):R) * z^(k-min k 3) * y^k *
        ((Ub.raw 0).map (atTerm z E r i y ∘ lhs 0)).sum := by
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, atTerm, lhs, rhs, pow_zero, mul_one, pow_add,
    Int.cast_mul, Int.cast_neg]
  ring

theorem residual_eq (z E r i y : R) (k : ℕ) (hk : k ≤ 5) :
    E^4*z^(off k) * residual k z E r i y =
      walkValue z E r i k - walkValue z E r i 0 * (z^2*y)^k * (Pressure.z (2*k+4) : R) := by
  rw [residual, row, List.map_append, List.sum_append, List.map_map, List.map_map, mul_add,
    value_eq _ _ _ _ _ _ hk, rhs_eq, ← value_eq _ _ _ _ y 0 (by decide),
    Pressure.z_table_le_twenty _ (by omega)]
  have he : z^(off k) * z^(k-min k 3) = z^(off 0) * (z^2)^k := by
    rw [← pow_add, ← pow_mul, ← pow_add, show off k + (k-min k 3) = off 0 + 2*k by
      unfold off; omega]
  rw [mul_pow]
  linear_combination -(Residue.pressure (2*k+4):R) * y^k * E^4 *
    ((Ub.raw 0).map (atTerm z E r i y ∘ lhs 0)).sum * he

open MvPolynomial

def mon (m : Term) : TableRing := atTerm (X 0) (X 1) (X 2) (X 3) (X 4) m

def poly (k : ℕ) : TableRing := (List.map mon (row k)).sum

def point : Fin 5 → ℤ := ![14982,33961,2673,20808,152242]

theorem sample_monomial (m : Term) : eval point (mon m) = sample m := by
  simp [mon, atTerm, point, sample]

theorem formal_diff (m : Term) (a : Fin 5) :
    pderiv a (mon m) = mon (diff a.val m) := by
  fin_cases a <;> simp [mon, atTerm, diff] <;> ring

theorem jet_value (k : ℕ) : eval point (poly k) = ((row k).map sample).sum := by
  simp [poly,map_list_sum,List.map_map,Function.comp_def,sample_monomial]

theorem jet_derivative (k : ℕ) (a : Fin 5) :
    eval point (pderiv a (poly k)) = ((row k).map (sample ∘ diff a.val)).sum := by
  simp only [poly, map_list_sum, List.map_map, Function.comp_def, formal_diff, sample_monomial]

theorem values_link (k : Fin 5) : eval point (poly (k.val+1)) % 3^11 = 0 := by
  rw [jet_value]
  have e := congrArg (fun l : List ℤ => l[k.val]?) vanishing
  fin_cases k <;> exact Option.some.inj e

private theorem grid (f : ℕ → ℕ → ℤ) (k a : Fin 5) :
    ((([1,2,3,4,5].map fun n => (List.range 5).map (f n))[k.val]?.getD [])[a.val]?).getD 0 =
      f (k.val+1) a.val := by
  fin_cases k <;> fin_cases a <;> rfl

theorem matrix_link (k a : Fin 5) :
    matrix k a = eval point (pderiv a (poly (k.val+1))) % 3^6 := by
  rw [jet_derivative]
  exact grid (fun n j => ((row n).map (sample ∘ diff j)).sum % 3^6) k a

def jacobian : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun k a => eval point (pderiv a (poly (k.val+1)))

theorem determinant_check : jacobian.det % 3^6 = 486 := by
  let f : ℤ →+* ZMod 729 := Int.castRingHom _
  have h : f.mapMatrix jacobian = f.mapMatrix matrix := by
    ext k a
    change ((eval point (pderiv a (poly (k.val+1))) : ℤ) : ZMod 729) = ↑(matrix k a)
    rw [matrix_link, ZMod.intCast_eq_intCast_iff]
    exact (Int.mod_modEq _ _).symm
  have e : (jacobian.det : ZMod 729) = (matrix.det : ZMod 729) := by
    change f jacobian.det = f matrix.det
    rw [RingHom.map_det, RingHom.map_det, h]
  have he := (ZMod.intCast_eq_intCast_iff _ _ 729).mp e
  exact Eq.trans (show jacobian.det % 3^6 = matrix.det % 3^6 from he) det_residue

end Turns.Reversal.Shared.LocalSample
