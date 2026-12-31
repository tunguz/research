import Turns.CycleScale
import Turns.EulerCyclic

/-!
# Clearing the multiplier in the scaled trace equations

The degree-zero logarithmic derivative vanishes independently of the
dimension of the walk. In each positive degree the same two nonzero
integers clear the rational multiplier, before any reduction.
-/

namespace Turns.CycleScale
open Walk CyclicDescent PowerSeries

theorem pressure_general {R L : Type*} [CommRing R] [Field L] [CharZero L]
    (f : R →+* L) (hf : Function.Injective f) {q : ℚ} (hq : q ≠ 0)
    {s : R} {T : Blocks R}
    (hm : ∀ n : ℕ, 0 < n → f (moment T n) =
      6 * algebraMap ℚ L (-2 / q) * Pressure.z n * f s ^ n) :
    Euler.PressureRows s (mk (fun n => if n = 0 then 0 else -moment T n)) := by
  have hq' : algebraMap ℚ L q ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ L).injective).mpr hq
  have he : (q.den : L) * algebraMap ℚ L q = (q.num : L) := by
    simpa only [map_mul, map_natCast, map_intCast] using
      congrArg (algebraMap ℚ L) q.den_mul_eq_num
  have h (n : ℕ) : (q.den : R) * coeff n (Euler.scaledV s) =
      (q.num : R) * (if n = 0 then 0 else -moment T n) := by
    rw [Euler.scaledV, coeff_rescale, coeff_map, coeff_mk, Int.coe_castRingHom]
    by_cases hn : n = 0
    · have hz : Pressure.V 0 = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [Pressure.V_cast]
        norm_num
      simp [hn,hz]
    rw [ite_eq_right hn]
    apply hf
    rw [map_mul, map_natCast, map_mul, map_pow, map_intCast, map_mul, map_intCast,
      map_neg, hm n (Nat.pos_of_ne_zero hn), Pressure.V, Int.cast_mul, Int.cast_ofNat,
      ← he, map_div₀, map_neg, map_ofNat]
    field_simp
    ring
  refine ⟨q.den,q.num.natAbs,q.den_ne_zero,Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq),?_⟩
  rcases q.num.natAbs_eq with hpos | hneg
  · left
    ext n
    rw [coeff_natCast_mul, coeff_natCast_mul, coeff_mk, h, show (q.num : R) = q.num.natAbs from by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := R)) hpos]
  · right
    ext n
    rw [map_add, coeff_natCast_mul, coeff_natCast_mul, coeff_mk, h, show (q.num : R) = -(q.num.natAbs : R) from by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast (R := R)) hneg,
      neg_mul, neg_add_cancel, map_zero]

theorem pressure_rows {q : ℚ} (hq : q ≠ 0) {s : O} {p : Fin 7 → O}
    (hm : ∀ n : ℕ, 0 < n → ι (moment (model p) n) =
      6 * algebraMap ℚ F (-2 / q) * Pressure.z n * ι s ^ n) :
    Euler.PressureRows s (mk (fun n => if n = 0 then 0 else -moment (model p) n)) :=
  pressure_general ι hi hq hm

end Turns.CycleScale
