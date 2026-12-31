import Turns.ReversalStraightMarkRows
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Total parameter degree for the marked algebra

Neither the Laurent exponents nor the auxiliary τ contribute to this
degree. Multiplication therefore preserves the filtration even when
those exponents cancel.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open Finset

def deg (u : Deg) : ℕ := ∑ i, u.1 i

theorem deg_add (u v : Deg) : deg (u+v) = deg u + deg v := by
  simp only [deg,Prod.fst_add,Pi.add_apply,sum_add_distrib]

def high (K : Type*) [CommRing K] (n : ℕ) : Ideal (Rep K) where
  carrier := {f | ∀ u, deg u < n → f.coeff u = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg u hu
    exact by simp [hf u hu,hg u hu]
  smul_mem' := by
    intro f g hg u hu
    change (f*g).coeff u = 0
    by_contra h
    obtain ⟨a,b,_,hb,rfl⟩ := mul_split h
    rw [deg_add] at hu
    exact hb (hg b (by omega))

variable {K : Type*} [CommRing K] {f g : Rep K} {n m : ℕ}

theorem high_mem : f ∈ high K n ↔ ∀ u, deg u < n → f.coeff u = 0 := Iff.rfl

theorem high_mul (hf : f ∈ high K n) (hg : g ∈ high K m) : f*g ∈ high K (n+m) := by
  intro u hu
  by_contra h
  obtain ⟨a,b,ha,hb,rfl⟩ := mul_split h
  rw [deg_add] at hu
  have hn : n ≤ deg a := le_of_not_gt fun h => ha (high_mem.mp hf a h)
  exact hb (high_mem.mp hg b (by omega))

theorem high_pow (hf : f ∈ high K 1) (n : ℕ) : f^n ∈ high K n := by
  induction n with
  | zero => exact high_mem.mpr (fun _ h => (Nat.not_lt_zero _ h).elim)
  | succ n ih => rw [pow_succ]; exact high_mul ih hf

theorem param_mem (i : Fin 6) : (param i : Rep K) ∈ high K 1 := by
  intro u hu
  rw [param,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · subst u
    have he : deg (Pi.single i 1,0,0) = 1 := by
      unfold deg
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    omega
  · rfl

end Turns.Reversal.Straight.Mark.Projection
