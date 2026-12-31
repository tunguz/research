import Turns.ReversalStraightSubstituteZero
import Turns.ReversalStraightResonanceFrozen

/-! # Exact specialization of a truncated logarithm at ρ = 0

The active inverses were cut off at finite order t. The scalar factors
1 - Vᵢ^t left by the cutoff are kept throughout the algebraic reduction.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open Finset
open scoped LaurentPolynomial

variable {R : Type*} [CommRing R]

def keepZero (R : Type*) [CommRing R] : Rep R →+ Rep R where
  toFun f := .ofCoeff (f.coeff.filter (fun t => t.1 5 = 0))
  map_zero' := by ext; simp [Finsupp.filter_apply]
  map_add' f g := by simp [Finsupp.filter_add]

theorem keepZero_coeff (f : Rep R) (t : Deg) :
    (keepZero R f).coeff t = if t.1 5 = 0 then f.coeff t else 0 := by
  simp [keepZero,Finsupp.filter_apply]

theorem keepZero_single (r : R) (t : Deg) :
    keepZero R (.single t r) = if t.1 5 = 0 then .single t r else 0 := by
  ext s
  rw [keepZero_coeff]
  by_cases h : s = t
  · subst s; split <;> simp
  · split_ifs <;> simp [h]

def freeze (R : Type*) [CommRing R] : Rep R →+* Rep R where
  __ := keepZero R
  map_one' := by
    change keepZero R (.single 0 1) = .single 0 1
    rw [keepZero_single]; simp
  map_mul' f g := by
    change keepZero R (f*g) = keepZero R f * keepZero R g
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f,← AddMonoidAlgebra.sum_coeff_single g]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f,← AddMonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum,Finset.sum_mul,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [AddMonoidAlgebra.single_mul_single,keepZero_single,keepZero_single,keepZero_single]
    by_cases hi : i.1 5 = 0 <;> by_cases hj : j.1 5 = 0 <;>
      simp [hi,hj,AddMonoidAlgebra.single_mul_single]

theorem freeze_coeff (f : Rep R) (t : Deg) :
    (freeze R f).coeff t = if t.1 5 = 0 then f.coeff t else 0 := keepZero_coeff _ _

@[simp] theorem freeze_C (a : R) : freeze R (C a) = C a := by
  change keepZero R _ = _
  rw [C,keepZero_single]; simp

@[simp] theorem freeze_axis (i : Fin 3) (m : ℤ) : freeze R (axis i m) = axis i m := by
  change keepZero R _ = _
  rw [axis,keepZero_single]; simp

@[simp] theorem freeze_tau : freeze R tau = tau := by
  change keepZero R _ = _
  rw [tau,keepZero_single]; simp

@[simp] theorem freeze_param (j : Fin 6) : freeze R (param j) = if j = 5 then 0 else param j := by
  change keepZero R _ = _
  rw [param,keepZero_single]
  by_cases h : j=5
  · simp [h]
  · simp [h,Ne.symm h]

theorem freeze_logSum (n : ℕ) (a : ℕ → R) (f : Rep R) :
    freeze R (logSum n a f) = logSum n a (freeze R f) := by simp [logSum]

def embed (R : Type*) [CommRing R] : R →+* Rep R := AddMonoidAlgebra.singleZeroRingHom

theorem embed_eq (x : R) : embed R x = C x := rfl

theorem geo_zero {n : ℕ} (hn : 0 < n) (x : Rep R) (hx : freeze R x = 0) :
    freeze R (geo n x) = 1 := by
  rw [geo,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn),pow_zero,map_one]
  intro i _ hi
  rw [map_pow,hx,zero_pow hi]
