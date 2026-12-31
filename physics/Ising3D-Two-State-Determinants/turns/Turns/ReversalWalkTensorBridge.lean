import Turns.ReversalWalkTensorNorm
import Turns.ReversalWalkTensorScale
import Turns.ReversalPolesReduce

/-!
# From integral coordinates to the matched norm

The matrices themselves are allowed poles. The valuation ring only contains
the eight scaled scalar coordinates. Hence we first descend the determinant
using the invariant identity, and only then take its multiplicative constant
term. The pressure equations hold at every positive order.
-/

noncomputable section
namespace Turns.Reversal.Poles
open PowerSeries Walk ReversalTensor

section Clear
variable {O L : Type*} [CommRing O] [Field L] [CharZero L]

/-- A single clearing of integer denominators for all coefficient orders. -/
private theorem pressureRows_of_coeff (f : O →+* L) (hf : Function.Injective f)
    {Q : ℚ} (hQ : Q ≠ 0) {s : O} {W : PowerSeries O}
    (hw : ∀ n, f (coeff n W) = -(6 * (Q : L) * (Pressure.z n : L) * f s ^ n)) :
    Euler.PressureRows s W := by
  let q := -Q / 2
  have hq : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hQ) (by norm_num)
  have he : (q.den : L) * (-(Q : L) / 2) = (q.num : L) := by
    have h : (q.den : L) * (q : L) = (q.num : L) := by
      exact_mod_cast q.den_mul_eq_num
    simpa only [q, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using h
  have hh (n : ℕ) : (q.num : O) * coeff n (Euler.scaledV s) = (q.den : O) * coeff n W := by
    apply hf
    rw [Euler.scaledV, coeff_rescale, coeff_map, coeff_mk, Int.coe_castRingHom, map_mul, map_intCast,
      map_mul, map_pow, map_intCast, map_mul, map_natCast, hw, Pressure.V, Int.cast_mul,
      Int.cast_ofNat, ← he]
    ring
  refine ⟨q.num.natAbs, q.den, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq), q.den_ne_zero, ?_⟩
  rcases q.num.natAbs_eq with hp | hn
  · left
    ext n
    rw [coeff_natCast_mul, coeff_natCast_mul, ← hh, show (q.num : O) = q.num.natAbs from by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := O)) hp]
  · right
    ext n
    rw [map_add, coeff_natCast_mul, coeff_natCast_mul, ← hh, show (q.num : O) = -(q.num.natAbs : O) from by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast (R := O)) hn,
      neg_mul, add_neg_cancel, map_zero]

end Clear

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  {Q : ℚ} {s : K} {A B D : Mat K} {p : Pt (integers K)}

theorem Represents.coords (he : Represents p A B D) (h : Rows Q s A B D) :
    Reversal.coords A B D = restore ((integers K).subtype ∘ p) := by
  rw [he]
  funext i
  fin_cases i <;> simp [Reversal.coords, restore, compressed, det_reversal h.reversal]
  ring

theorem Represents.detSeries (he : Represents p A B D) (h : Rows Q s A B D) :
    LogDet.detSeries (symbol (ruleOf A B D)) =
      LaurentNorm.change (integers K).subtype (series (restore p)) :=
  series_lift _ A B D p (he.coords h)

theorem Represents.coeff_V (he : Represents p A B D) (h : Rows Q s A B D) (n : ℕ) :
    (integers K).subtype (coeff n (LaurentNorm.V (series (restore p)))) =
      -(6 * (Q : K) * (Pressure.z n : K) * s ^ n) := by
  cases n with
  | zero =>
    have hz : Pressure.z 0 = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Pressure.z_cast]
      norm_num
    simp [LaurentNorm.V, hz]
  | succ n =>
    rw [LaurentNorm.V, coeff_succ_X_mul, coeff_mk,
      LaurentNorm.map_ghost _ (constant_series _), ← he.detSeries h,
      LaurentNorm.ghost_det, h _ (Nat.succ_pos _)]

theorem Normalized.pressureRows (h : Normalized Q s A B D p) (hQ : Q ≠ 0)
    {s₀ : integers K} (hs : (s₀ : K) = s) :
    Euler.PressureRows s₀ (LaurentNorm.V (series (restore p))) := by
  apply pressureRows_of_coeff (integers K).subtype (fun _ _ he => Subtype.ext he) hQ
  change ∀ n, _ = -(6 * (Q : K) * (Pressure.z n : K) * (s₀ : K) ^ n)
  rw [hs]
  exact h.repr.coeff_V h.eq

end Turns.Reversal.Poles
