import Turns.ReversalNormTensor
import Turns.ReversalNormExponent
import Turns.LaurentNorm

/-!
# From an isolated point to its norm

The Laurent lift reduces to precisely the common-turn tensor at that
point. Hence its multiplicative norm reduces to the norm of the tensor,
even when division of the logarithmic derivative is impossible in residue.
-/
noncomputable section
namespace Turns.ReversalNorm
open ReversalTensor PowerSeries LaurentNorm

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_point (φ : R →+* S) (j : Fin 7) : φ ∘ point j = point j := by
  funext i
  fin_cases j <;> fin_cases i <;> simp [point, map_ofNat]

theorem map_listed (φ : R →+* S) (j : Fin 7) (n : ℕ) (Z : Fin 3 → R) :
    φ (listed j n Z) = listed j n (φ ∘ Z) := by
  simp only [listed, map_list_sum, List.map_map, Function.comp_def, map_mul, map_pow,
    map_natCast]

theorem map_candidate (φ : R →+* S) (j : Fin 7) (t : R) (Z : Fin 3 → R) :
    φ (candidate j t Z) = candidate j (φ t) (φ ∘ Z) := by
  simp only [candidate, map_sub, map_sum, map_one, map_mul, map_pow, map_listed]

theorem liftDet_eq (j : Fin 7) : liftDet j = candidate j X (C ∘ ax) := by
  rw [liftDet, candidate]
  congr 1
  ext n : 1
  simp only [coeff_mk, map_sum, ← map_listed, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · exact liftCoeff_large j n (by omega)

theorem lift_series [CharP R 3] (j : Fin 7) :
    change (Int.castRingHom R) (liftDet j) = series (restore (point j)) := by
  have hi : Function.Injective (scalar (R := R)) := by
    intro a b hab
    have e : AddMonoidAlgebra.single (0 : Site) a = AddMonoidAlgebra.single 0 b :=
      C_injective hab
    simpa using congrArg (fun z : Walk.Laurent R => z.coeff 0) e
  let : CharP (Series R) 3 := charP_of_injective_ringHom hi 3
  rw [series, map_restore, map_point, liftDet_eq, map_candidate, change, map_X, ← tensor_eq]
  congr 1
  funext i
  simp only [Function.comp_apply, map_C, ax, map_add, AddMonoidAlgebra.mapRingHom_single,
    map_one, mul_add, Pi.add_apply, weight]

theorem norm_row (F : Type*) [Field F] [CharP F 3] (j : Fin 7)
    (hg : ∀ n : ℕ, n < 72 → ghost (liftDet j) n = ghostTable j (n+1)) :
    IsolatedNorm j (normSeries (series (restore (point j : Fin 8 → F)))) := by
  rw [← lift_series, ← map_normSeries]
  apply isolated_of_ghosts (normSeries_constant _)
  intro n hn
  rw [(solves (liftDet_one j)).2]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hg k (by have := Finset.mem_range.mp hk; omega)]

end Turns.ReversalNorm
