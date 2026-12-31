import Turns.ReversalPolesBridge
import Turns.ReversalProjectionProject

/-!
# Homogeneity of the projective lift

Rescaling the radial variable by the longitudinal unit factors the
entire lift into one monomial times a series over the scalar ring.
This also determines the longitudinal exponent beyond the cutoff.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset PowerSeries Infinity.Jet.Transform
open scoped LaurentPolynomial PowerSeries

variable {K R : Type*} [CommRing K] [CommRing R]

private theorem rescale_const (u a : R) : rescale u (C a) = C a := by
  ext1 j
  rw [coeff_rescale, coeff_C]
  split
  · subst j
    simp
  · simp

private theorem rescale_units (φ : K →+* R) (u : Rˣ) (i : ℤ) :
    rescale u.val ((units u)^i).val =
      C ((u^i).val) * PowerSeries.map φ ((units (1 : Kˣ))^i).val := by
  have hu : Units.map (rescale u.val).toMonoidHom (units u) =
      Units.map (C (R := R)).toMonoidHom u *
        Units.map (PowerSeries.map φ).toMonoidHom (units (1 : Kˣ)) := by
    apply Units.ext
    change rescale u.val (units u).val =
      C u.val * PowerSeries.map φ (units (1 : Kˣ)).val
    rw [units_val,units_val,map_sub,rescale_X,rescale_const,map_sub,map_X,
      Units.val_one,map_one,map_one,mul_sub,mul_one]
  have he := congrArg (fun v : R⟦X⟧ˣ => (v^i).val) hu
  rw [mul_zpow, ← map_zpow, ← map_zpow, ← map_zpow, Units.val_mul] at he
  exact he

private theorem rescale_lift (φ : K →+* R) (u : Rˣ)
    (n : ℕ) (f : K[T;T⁻¹]) (h : Infinity.Jet.Cut n f) :
    rescale u.val (lift φ u n f) =
      C (u.val^n) * PowerSeries.map φ (lift (RingHom.id K) 1 n f) := by
  rw [reconstruct f]
  simp only [map_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := le_of_not_gt fun he => Finsupp.mem_support_iff.mp hi (h i he)
  have hs : (u^i).val * u.val^((n:ℤ)-i).toNat = u.val^n := by
    rw [← Units.val_pow_eq_pow_val,← Units.val_mul,← zpow_natCast,← zpow_add,
      show i + (↑((n:ℤ)-i).toNat : ℤ) = (n:ℤ) by omega,
      zpow_natCast,Units.val_pow_eq_pow_val]
  rw [lift_single,lift_single,map_mul,map_mul,rescale_const,rescale_units φ,
    map_pow,rescale_X,mul_pow,map_mul (PowerSeries.map φ),map_mul (PowerSeries.map φ),
    map_pow (PowerSeries.map φ),map_X,map_C,RingHom.id_apply,← hs,map_mul,map_pow]
  ring

/-- At every radial order the lifted coefficient is a single scalar monomial. -/
theorem lift_slope (n j : ℕ) (f : K[T;T⁻¹]) (h : Infinity.Jet.Cut n f) :
    ∃ a : K, coeff j (lift (scal K) (x K) n f) =
      scal K a * ((x K)^((n:ℤ)-j)).val := by
  refine ⟨coeff j (lift (RingHom.id K) 1 n f), ?_⟩
  have he := congrArg (coeff j) (rescale_lift (scal K) (x K) n f h)
  rw [coeff_rescale,coeff_C_mul,coeff_map] at he
  apply ((x K).isUnit.pow j).mul_left_cancel
  rw [he,mul_left_comm,← Units.val_pow_eq_pow_val (x K) j,← Units.val_mul,← zpow_natCast,
    ← zpow_add,show (j:ℤ) + ((n:ℤ)-j) = (n:ℤ) by omega, zpow_natCast,Units.val_pow_eq_pow_val,mul_comm]

/-- The clearing power cancels from the longitudinal exponent. -/
theorem norm_slope (n k j : ℕ) (f : K[T;T⁻¹]) (h : Infinity.Jet.Cut (↑(n+k : ℕ)) f) :
    ∃ a : K, coeff j (C (((x K)⁻¹).val^k) * lift (scal K) (x K) (n+k) f) =
      scal K a * ((x K)^((n:ℤ)-j)).val := by
  obtain ⟨a,ha⟩ := lift_slope (n+k) j f h
  refine ⟨a, ?_⟩
  rw [coeff_C_mul,ha,mul_left_comm,← Units.val_pow_eq_pow_val,← Units.val_mul,
    inv_pow,← zpow_natCast,← zpow_neg,← zpow_add,
    show -(k:ℤ) + (↑(n+k : ℕ) - j) = (n:ℤ)-j by omega]

end Turns.Reversal.Straight.Flux
