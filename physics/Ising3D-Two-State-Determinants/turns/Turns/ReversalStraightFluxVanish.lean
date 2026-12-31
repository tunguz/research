import Turns.ReversalStraightFluxProject
import Turns.ReversalStraightFluxTall

/-!
# Finite-support relations killed by the mixed phase coefficients

Read the cleared Y-power back at each pair of support indices. This
works before taking any limit and allows negative net Y-degrees. The
relations VⱼVⱼ⁻¹ = 1 and Y Y⁻¹ = 1 are then identities on individual
terms of the functional.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet

open scoped LaurentPolynomial PowerSeries
open Finset MvPolynomial

variable {K : Type*} [CommRing K]

private def read (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (r : Extra) (a : K[T;T⁻¹]) : K :=
  if index u r = d then
    ((∏ j, phaseWeight m u r j : ℤ) : K) *
      (if waveCount m r ≤ n + (u 6 + activeCount m r) then
        PowerSeries.coeff (n + (u 6 + activeCount m r) - waveCount m r) (Decay.expand a) else 0)
  else 0

private theorem read_sum (m : ℕ) (d : Exp) (n : ℕ) (f : Ring K) :
    frontCoeff m d n f =
    f.coeff.sum (fun u a => ∑ r ∈ window d, read m d n u r a) := by
  rw [frontCoeff, projected, map_sum, map_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [projTerm, read]
  split
  · rename_i h
    have hf : u 6 + activeCount m r ≤ needed d f := by
      have hs := le_sup (f := fun u : Index => u 6) hu
      have h₁ := count m r
      have h₂ := congrFun h 5
      change u 5 + ∑ j, r j = d 5 at h₂
      rw [needed, add_comm (d 5)]
      exact Nat.add_le_add hs (by omega)
    rw [map_mul, expand_const, PowerSeries.coeff_C_mul, map_mul, map_pow, expand_Y,
      PowerSeries.coeff_mul_X_pow']
    congr 1
    refine if_congr (by omega) ?_ rfl
    exact congrArg (fun t => PowerSeries.coeff t (Decay.expand (f.coeff u))) (by omega)
  · rw [map_zero, map_zero]

private theorem read_monomial (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (a : K[T;T⁻¹]) :
    frontCoeff m d n (monomial u a) = ∑ r ∈ window d, read m d n u r a := by
  rw [read_sum]
  change (Finsupp.single u a).sum _ = _
  apply Finsupp.sum_single_index
  simp [read]

private theorem pair_read (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (r : Extra)
    (a : K[T;T⁻¹]) (j : Fin 3) :
    read m d n (Finsupp.single (vi j) 1 + (Finsupp.single (zi j) 1 + u)) r a =
      read m d n u r a := by
  let t := Finsupp.single (vi j) 1 + (Finsupp.single (zi j) 1 + u)
  have ht (k : Fin 16) (hk : k.val < 10) : t k = u k := by
    have hv : vi j ≠ k := by intro h; have := congrArg Fin.val h; unfold vi at this; simp at this; omega
    have hz : zi j ≠ k := by intro h; have := congrArg Fin.val h; unfold zi at this; simp at this; omega
    simp [t,hv,hz]
  have hidx : index t r = index u r := by
    rw [index, index, ht 0 (by decide), ht 1 (by decide), ht 2 (by decide),
      ht 3 (by decide), ht 4 (by decide), ht 5 (by decide)]
  have hw (k : Fin 3) : phaseWeight m t r k = phaseWeight m u r k := by
    have hv : (t (vi k):ℤ) - t (zi k) = (u (vi k):ℤ) - u (zi k) := by
      fin_cases j <;> fin_cases k <;> simp [t,vi,zi]
    rw [phaseWeight, phaseWeight, hv, ht (wi k) (by simp [wi]; omega)]
  change read m d n t r a = _
  simp only [read, hidx, ht 6 (by decide), hw]

theorem frontCoeff_vi (m n : ℕ) (d : Exp) (f : Ring K) (j : Fin 3) (_hj : j.val < m) :
    frontCoeff m d n ((X (vi j) * X (zi j) - 1) * f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, frontCoeff_add, hf, hg, add_zero]
  | monomial u a =>
    rw [sub_mul, one_mul, frontCoeff_sub, mul_assoc, X, X, monomial_mul_monomial, one_mul,
      monomial_mul_monomial, one_mul, read_monomial, read_monomial, sub_eq_zero]
    exact sum_congr rfl fun r _ => pair_read _ _ _ _ _ _ _

private theorem y_read (m : ℕ) (d : Exp) (n : ℕ) (u : Index) (r : Extra)
    (a : K[T;T⁻¹]) :
    read m d n (Finsupp.single 6 1 + u) r (Y K * a) = read m d n u r a := by
  let t := Finsupp.single (6 : Fin 16) 1 + u
  have ht (k : Fin 16) (hk : (6 : Fin 16) ≠ k) : t k = u k := by
    simp [t,hk]
  have h6 : t 6 = 1 + u 6 := by simp [t]
  have hidx : index t r = index u r := by
    rw [index, index, ht 0 (by decide), ht 1 (by decide), ht 2 (by decide),
      ht 3 (by decide), ht 4 (by decide), ht 5 (by decide)]
  have hw (k : Fin 3) : phaseWeight m t r k = phaseWeight m u r k := by
    rw [phaseWeight, phaseWeight, ht (vi k) (by fin_cases k <;> decide),
      ht (zi k) (by fin_cases k <;> decide), ht (wi k) (by fin_cases k <;> decide)]
  change read m d n t r (Y K * a) = _
  simp only [read,hidx,h6,hw,map_mul,expand_Y]
  split
  · congr 1
    split
    · split
      · rw [show n + (1 + u 6 + activeCount m r) - waveCount m r =
            n + (u 6 + activeCount m r) - waveCount m r + 1 by omega,
          PowerSeries.coeff_succ_X_mul]
      · rw [show n + (1 + u 6 + activeCount m r) - waveCount m r = 0 by omega]
        simp
    · rw [ite_eq_right (by omega)]
  · rfl

theorem frontCoeff_Y (m n : ℕ) (d : Exp) (f : Ring K) :
    frontCoeff m d n ((C (Y K) * X 6 - 1) * f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add, frontCoeff_add, hf, hg, add_zero]
  | monomial u a =>
    rw [sub_mul, one_mul, frontCoeff_sub, mul_assoc, X, monomial_mul_monomial, one_mul,
      C_mul_monomial, read_monomial, read_monomial, sub_eq_zero]
    exact sum_congr rfl fun r _ => y_read _ _ _ _ _ _

/-- The signed cost of a surviving Taylor summand is its former
parameter and phase cost plus the final power of ρ and the Taylor
index. This bound concerns all windows, including the single-wave
and zero-active-axis sectors. -/
private theorem charge_read (m n : ℕ) (u : Index) (r : Extra)
    (hw : (∏ j, phaseWeight m u r j) ≠ 0)
    (h : waveCount m r ≤ n + (u 6 + activeCount m r)) :
    charge m u + (n + (u 6 + activeCount m r) - waveCount m r : ℕ) =
      cost m u + index u r 5 + n := by
  have hu :
      (∑ j : Fin 3, if j.val < m then 0 else (u (wi j):ℤ)) =
      2 * (waveCount m r : ℤ) := by
    rw [waveCount, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split
    · simp
    · rename_i hj
      have hz : u (wi j) = 2*r j := by
        by_contra hne
        apply hw
        apply prod_eq_zero (mem_univ j)
        rw [phaseWeight, ite_eq_right hj, ite_eq_right hne]
      simp [hz]
  have ht : index u r 5 = u 5 + ∑ j, r j := rfl
  rw [charge, hu, ht, ← count m r]
  omega

theorem frontCoeff_tall (m n : ℕ) (d : Exp) (f : Ring K)
    (h : Tall m (5 * ((∑ j, d j : ℕ) : ℤ) + 2 * d 5 + n + 1) f) :
    frontCoeff m d n f = 0 := by
  rw [read_sum]
  refine sum_eq_zero fun u _ => sum_eq_zero fun r _ => ?_
  rw [read]
  split
  · rename_i hr
    by_cases hw : (∏ j, phaseWeight m u r j) = 0
    · rw [hw, Int.cast_zero, zero_mul]
    split
    · rename_i hy
      suffices hlt : charge m u + (n + (u 6 + activeCount m r) - waveCount m r : ℕ) <
          5 * ((∑ j, d j : ℕ) : ℤ) + 2 * d 5 + n + 1 by rw [h u _ hlt,mul_zero]
      rw [charge_read _ _ _ _ hw hy,hr]
      have hc := cost_le m u r hw
      rw [hr] at hc
      have hd : d 5 ≤ ∑ j, d j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 5)
      omega
    · rw [mul_zero]
  · rfl

end Turns.Reversal.Straight.Infinity.Jet

