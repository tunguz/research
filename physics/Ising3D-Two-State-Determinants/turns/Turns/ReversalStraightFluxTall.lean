import Turns.ReversalStraightFluxStableBasic
import Turns.ReversalStraightGrowthTaylor

/-!
# Joint filtration of phases, parameters and Taylor order

The placeholder for Y⁻¹ costs one negative degree. A passive wave
contributes twice and a power of ρ receives one additional degree.
All products use finite coefficient sums, including the Taylor
expansions of the Laurent coefficients.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset MvPolynomial
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K] {m : ℕ} {a b : ℤ} {x z : Ring K}

def charge (m : ℕ) (u : Index) : ℤ :=
  cost m u + u 5 - u 6 + ∑ j : Fin 3, if j.val < m then 0 else (u (wi j):ℤ)

def Tall (m : ℕ) (k : ℤ) (f : Ring K) : Prop :=
  ∀ (u : Index) (j : ℕ), charge m u + j < k →
    PowerSeries.coeff j (Decay.expand (f.coeff u)) = 0

theorem charge_zero (m : ℕ) : charge m 0 = 0 := by simp [charge,cost_zero]

theorem charge_add (m : ℕ) (p q : Index) :
    charge m (p+q) = charge m p + charge m q := by
  rw [charge,charge,charge,add_add_add_comm,← sum_add_distrib]
  congr 1
  · simp only [cost_add,Finsupp.add_apply,Nat.cast_add]; omega
  · refine sum_congr rfl fun _ _ => ?_
    split <;> simp [Finsupp.add_apply,Nat.cast_add]

namespace Tall

theorem mono (h : Tall m a x) (e : b ≤ a) : Tall m b x :=
  fun u j hu => h u j (hu.trans_le e)

theorem zero : Tall m a (0 : Ring K) := by
  intro u j _
  rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,map_zero,map_zero]

theorem c (k : K[T;T⁻¹]) : Tall m 0 (C k : Ring K) := by
  intro u j hu
  rw [coeff_C]
  split
  · subst u; rw [charge_zero] at hu; omega
  · rw [map_zero,map_zero]

theorem one : Tall m 0 (1 : Ring K) := by simpa using c (m:=m) (1:K[T;T⁻¹])
theorem two : Tall m 0 (2 : Ring K) := by simpa only [map_ofNat] using c (m:=m) (2:K[T;T⁻¹])
theorem four : Tall m 0 (4 : Ring K) := by simpa only [map_ofNat] using c (m:=m) (4:K[T;T⁻¹])
theorem eight : Tall m 0 (8 : Ring K) := by simpa only [map_ofNat] using c (m:=m) (8:K[T;T⁻¹])

theorem add (h : Tall m a x) (k : Tall m a z) : Tall m a (x+z) := by
  intro u j hu
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,map_add,h _ _ hu,k _ _ hu,add_zero]

theorem sub (h : Tall m a x) (k : Tall m a z) : Tall m a (x-z) := by
  intro u j hu
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,map_sub,map_sub,h _ _ hu,k _ _ hu,sub_zero]

theorem neg (h : Tall m a x) : Tall m a (-x) := by simpa using zero.sub h

theorem mul (h : Tall m a x) (k : Tall m b z) : Tall m (a+b) (x*z) := by
  intro u j hu
  rw [coeff_mul,map_sum,map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi,charge_add] at hu
  rw [map_mul,PowerSeries.coeff_mul]
  refine sum_eq_zero fun r hr => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hr, Nat.cast_add] at hu
  by_cases g : charge m i.1 + r.1 < a
  · rw [h _ _ g,zero_mul]
  · rw [k _ _ (by omega),mul_zero]

theorem pow (h : Tall m a x) (k : ℕ) : Tall m (a*k) (x^k) := by
  induction k with
  | zero => simp only [Nat.cast_zero,mul_zero,pow_zero]; exact one
  | succ k ih => rw [Nat.cast_succ,mul_add,mul_one,pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Ring K)
    (h : ∀ i ∈ s, Tall m a (f i)) : Tall m a (∑ i ∈ s, f i) := by
  intro u j hu
  rw [coeff_sum,map_sum,map_sum]
  exact sum_eq_zero fun i hi => h i hi _ _ hu

theorem geom (h : Tall m 0 x) (N : ℕ) : Tall m 0 (Jet.geom x N) :=
  sum _ _ fun i _ => (h.pow i).mono (by simp)

theorem var (j : Fin 16) (hj : a ≤ charge m (Finsupp.single j 1)) :
    Tall m a (X j : Ring K) := by
  intro u n hu
  rw [coeff_X]
  split
  · subst u; omega
  · rw [map_zero,map_zero]

theorem y : Tall m 1 (C (Y K) : Ring K) := by
  intro u j hu
  rw [coeff_C]
  split
  · subst u; rw [charge_zero] at hu
    rw [expand_Y,PowerSeries.coeff_X,ite_eq_right (by omega)]
  · rw [map_zero,map_zero]

theorem ratio : Tall m 1 (Jet.ratio K) := by
  rw [Jet.ratio,map_mul]
  exact (Tall.y.mul (c _)).neg

end Tall

end Turns.Reversal.Straight.Infinity.Jet

