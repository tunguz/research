import Turns.ReversalStraightConvBase

/-! # Finite parameter orders for the powers of a formal logarithm

All products here are in six-variable formal power series. The bound on the
power used later is per coefficient and independent of the Laurent degree.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Formal
open Finset MvPowerSeries
open scoped LaurentPolynomial PowerSeries

variable {R : Type*} [CommRing R]

abbrev Multi := Fin 6 →₀ ℕ
abbrev Ps (R : Type*) := MvPowerSeries (Fin 6) R

def index : Exp ≃ Multi := Finsupp.equivFunOnFinite.symm

def params (L : Exp → R) : Ps R := fun i => L (index.symm i)

theorem param_coeff (L : Exp → R) (d : Exp) : coeff (index d) (params L) = L d := rfl

theorem index_zero : index 0 = 0 := by ext i; rfl

theorem index_add (d e : Exp) : index (d+e) = index d + index e := by ext i; rfl

theorem pair_coeff (f g : Ps R) (d : Exp) :
    coeff (index d) (f*g) = ∑ ab ∈ expPairs d,
      coeff (index ab.1) f * coeff (index ab.2) g := by
  rw [coeff_mul]
  symm
  apply sum_equiv (Equiv.prodCongr index index) _ (by intro _ _; rfl)
  intro ab
  change _ ↔ (index ab.1,index ab.2) ∈ antidiagonal (index d)
  rw [mem_expPairs,Finset.HasAntidiagonal.mem_antidiagonal]
  change d = ab.1 + ab.2 ↔ index ab.1 + index ab.2 = index d
  rw [← index_add, index.injective.eq_iff, eq_comm]

theorem power_cutoff {L : Exp → R} (h : L 0 = 0) {n : ℕ} (d : Exp)
    (hn : (index d).degree < n) :
    coeff (index d) (params L ^ n) = 0 := by
  have hz : constantCoeff (params L) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,← index_zero,param_coeff,h]
  apply coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rw [hz,pow_one]) (by omega)

theorem degree_le {ab : Exp × Exp} {d : Exp} (h : ab ∈ expPairs d) :
    (index ab.1).degree ≤ (index d).degree := by
  rw [mem_expPairs.mp h,index_add,map_add]
  exact Nat.le_add_right _ _

variable {K : Type*} [NormedField K]

def eu (f : Ps K[T;T⁻¹]) : Ps K⟦X⟧ :=
  fun i => PowerSeries.X * PowerSeries.derivative (Decay.expand (coeff i f))

theorem coeff_eu (f : Ps K[T;T⁻¹]) (i : Multi) :
    coeff i (eu f) = PowerSeries.X * PowerSeries.derivative (Decay.expand (coeff i f)) := rfl

theorem eu_mul (f g : Ps K[T;T⁻¹]) :
    eu (f*g) = eu f * MvPowerSeries.map Decay.expand g +
      MvPowerSeries.map Decay.expand f * eu g := by
  ext1 i
  rw [coeff_eu,map_add,coeff_mul,coeff_mul,coeff_mul,map_sum,map_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun ab _ => ?_
  rw [coeff_eu,coeff_eu,coeff_map,coeff_map,map_mul,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem eu_pow (f : Ps K[T;T⁻¹]) (n : ℕ) :
    eu (f^(n+1)) = C (n+1 : K⟦X⟧) * (MvPowerSeries.map Decay.expand (f^n) * eu f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),eu_mul,ih,pow_succ,map_mul,Nat.cast_succ]
    simp only [map_add,map_one]
    ring

end Turns.Reversal.Straight.Infinity.Formal
