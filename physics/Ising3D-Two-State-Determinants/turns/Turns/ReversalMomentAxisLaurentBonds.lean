import Turns.ReversalMomentAxisLaurent
import Turns.ReversalMomentResidueSubstBonds
import Turns.ReversalDecayBackwardCT

/-!
# The Laurent projection agrees with bond substitution

All three integer powers of the D factors are allowed. The even series of
the actual three-phase product is the product of the individual averages.
The total τ exponent contributes the independent factor (1−t²)^u, including
for negative u. This statement is before any parameter specialization.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries
open Reversal.ProjectionMoments (factor factor_nat factor_add factor_coeff omegaSeries omega_coeff)
open Decay.Backward (substitute substitute_X triple_product pair ct_scalar_mul)
open Decay.Moment (ct)
open LaurentPolynomial (T)
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

private theorem pair_factor (K : Type*) [CommRing K] (j : ℤ) :
    pair (factor K j) (factor K j) = omegaSeries K j := by
  ext n
  rw [pair, coeff_mk, factor_coeff, omega_coeff, ← sq, mul_pow, pow_right_comm,
    neg_one_sq, one_pow, one_mul]

private def dir (K : Type*) [CommRing K] (i : Fin 3) (j : ℤ) : Bond K :=
  substitute i true (factor K j) * substitute i false (factor K j)

private theorem dir_nat (K : Type*) [CommRing K] (i : Fin 3) (n : ℕ) :
    dir K i (↑n) = (dunit K i ^ (↑n : ℤ)).val := by
  rw [dir, factor_nat, map_pow, map_pow, map_sub, map_sub, map_one, map_one,
    substitute_X, substitute_X, ← mul_pow, zpow_natCast, Units.val_pow_eq_pow_val,
    dunit_val, bondD_split]

private theorem dir_eq (K : Type*) [CommRing K] (i : Fin 3) (j : ℤ) :
    dir K i j = (dunit K i ^ j).val := by
  cases j with
  | ofNat n => exact dir_nat K i n
  | negSucc n =>
    let m := (↑(n+1 : ℕ) : ℤ)
    change dir K i (-m) = (dunit K i ^ (-m)).val
    have hd : dir K i (-m) * dir K i m = dir K i (-m+m) := by
      rw [dir, dir, dir, factor_add, map_mul, map_mul, mul_mul_mul_comm]
    apply (dunit K i ^ m).mul_left_inj.mp
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        ← dir_nat, hd, neg_add_cancel]
    exact (dir_nat K i 0).trans (by simp)

theorem ct_dunits (a b c : ℤ) :
    ct K ((dunit K 0 ^ a).val * (dunit K 1 ^ b).val * (dunit K 2 ^ c).val) =
      PowerSeries.expand 2 two_ne_zero
        (omegaSeries K a * omegaSeries K b * omegaSeries K c) := by
  let u : Fin 3 → K⟦X⟧ := fun i => factor K (![a,b,c] i)
  have h := triple_product u u
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at h
  change ct K (dir K 0 a * dir K 1 b * dir K 2 c) = PowerSeries.expand 2 two_ne_zero
    (pair (factor K a) (factor K a) * pair (factor K b) (factor K b) *
     pair (factor K c) (factor K c)) at h
  rwa [dir_eq, dir_eq, dir_eq, pair_factor, pair_factor, pair_factor] at h

private theorem ct_map_mul (x : K⟦X⟧) (P : Bond K) :
    ct K (PowerSeries.map AddMonoidAlgebra.singleZeroRingHom x * P) = x * ct K P := by
  ext1 n
  simp only [ct, coeff_mk, coeff_mul, coeff_map, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact AddMonoidAlgebra.coeff_single_zero_mul _ _ _

private theorem tau_mapped (K : Type*) [CommRing K] (j : ℤ) :
    PowerSeries.map AddMonoidAlgebra.singleZeroRingHom
      (PowerSeries.expand 2 two_ne_zero (Decay.expand (T j))) =
      (τunit K ^ j).val := by
  let φ : K⟦X⟧ →+* Bond K :=
    (PowerSeries.map AddMonoidAlgebra.singleZeroRingHom).comp (PowerSeries.expand 2 two_ne_zero).toRingHom
  have hh : Units.map φ.toMonoidHom (Decay.tauUnit K) = τunit K := by
    apply Units.ext
    rw [Units.coe_map, τunit_val]
    change φ (1-X) = 1-X^2
    rw [show φ = _ from rfl, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_one, expand_X,
      map_sub, map_one, map_pow, map_X]
  rw [Decay.expand, LaurentPolynomial.eval₂_T]
  change φ.toMonoidHom ((Decay.tauUnit K ^ j).val) = _
  rw [← Units.coe_map, map_zpow, hh]

theorem ct_tau_mul (j : ℤ) (P : Bond K) :
    ct K ((τunit K ^ j).val * P) =
      PowerSeries.expand 2 two_ne_zero (Decay.expand (T j)) * ct K P := by
  rw [← tau_mapped, ct_map_mul]

theorem project_single_bonds (i : Ix) (a : K) :
    PowerSeries.expand 2 two_ne_zero (Decay.expand (project (AddMonoidAlgebra.single i a))) =
      ct K (bonds K (AddMonoidAlgebra.single i a)) := by
  rw [project_single, bonds_single, ct_scalar_mul,
    mul_assoc ((τunit K ^ i.2.1).val * _), mul_assoc (τunit K ^ i.2.1).val, ← mul_assoc
      (dunit K 0 ^ i.2.2.1).val, ct_tau_mul, ct_dunits]
  simp only [map_mul, expand_axisLaurent, mul_assoc]
  rw [Decay.expand, LaurentPolynomial.eval₂_C, expand_C]

theorem project_bonds_series (P : Ph K) :
    PowerSeries.expand 2 two_ne_zero (Decay.expand (project P)) = ct K (bonds K P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => ext1 n; simp [ct]
  | single i a => exact project_single_bonds i a
  | add A B hA hB =>
    rw [map_add, map_add, map_add, hA, hB, map_add]
    ext1 n
    simp only [ct, coeff_mk, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem project_bonds (P : Ph K) (n : ℕ) :
    coeff n (Decay.expand (project P)) = (coeff (2*n) (bonds K P)).coeff 0 := by
  have h := congrArg (coeff (2*n)) (project_bonds_series P)
  rwa [coeff_expand_mul, ct, coeff_mk] at h

end Turns.ReversalMoment.Cone
