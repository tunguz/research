import Mathlib.Algebra.MvPolynomial.Funext
import Turns.LiftSpecialization

/-!
# Dominance from a smooth modular point

Smooth interpolation supplies every integral value in a fixed residue class,
independently for each output. This product of infinite sets is Zariski dense.
In particular, the determinant witness gives dominance without requiring an
inverse function theorem or estimates on any characteristic-zero coordinates.
-/

namespace Turns.Lift

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
variable {σ ι : Type*} [Finite σ] [Fintype ι] [DecidableEq ι]
variable {p : ℕ} [Fact p.Prime]

/-- Even restricting to the selected coordinates, and the locus where the
chosen Jacobian minor is nonzero, the image is Zariski dense. -/
theorem dominant_on_slice (F : ι → MvPolynomial σ ℤ) (e : ι → σ) (z : σ → ZMod p)
    (hJ : (Matrix.of fun i j => aeval z (pderiv (e j) (F i))).det ≠ 0)
    (P : MvPolynomial ι K)
    (hP : ∀ x : σ → K, (∀ s, s ∉ Set.range e → x s = ((z s).val : K)) →
      (Matrix.of fun i j => aeval x (pderiv (e j) (F i))).det ≠ 0 →
      eval (fun i => aeval x (F i)) P = 0) : P = 0 := by
  let a (i : ι) (n : ℕ) : ℕ := (aeval z (F i)).val + p * n
  let S (i : ι) : Set K := Set.range fun n => (a i n : K)
  have hinf (i : ι) : (S i).Infinite := by
    refine Set.infinite_range_of_injective fun m n h => ?_
    have hmn : a i m = a i n := Nat.cast_injective h
    exact Nat.mul_left_cancel (Fact.out : p.Prime).pos (Nat.add_left_cancel hmn)
  refine MvPolynomial.funext_set S hinf fun y hy => ?_
  choose n hn using fun i => hy i (Set.mem_univ i)
  let target (i : ι) : ℤ := a i (n i)
  have ht (i : ι) : aeval z (F i) = (target i : ZMod p) := by
    unfold target
    rw [Int.cast_natCast]
    unfold a
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨x, hfixed, hroot, hdet⟩ := interpolate K F e z target ht hJ
  have heq : (fun i => aeval x (F i)) = y := by
    funext i
    exact (hroot i).trans ((Int.cast_natCast _).trans (hn i))
  rw [map_zero, ← heq]
  exact hP x hfixed hdet

/-- The polynomial map has Zariski dense image. -/
theorem dominant (F : ι → MvPolynomial σ ℤ) (e : ι → σ) (z : σ → ZMod p)
    (hJ : (Matrix.of fun i j => aeval z (pderiv (e j) (F i))).det ≠ 0)
    (P : MvPolynomial ι K)
    (hP : ∀ x : σ → K, eval (fun i => aeval x (F i)) P = 0) : P = 0 :=
  dominant_on_slice K F e z hJ P (fun x _ _ => hP x)

/-- Equivalently, the coordinate polynomials over the target field are
algebraically independent. -/
theorem algebraicIndependent (F : ι → MvPolynomial σ ℤ) (e : ι → σ) (z : σ → ZMod p)
    (hJ : (Matrix.of fun i j => aeval z (pderiv (e j) (F i))).det ≠ 0) :
    AlgebraicIndependent K (fun i => MvPolynomial.map (algebraMap ℤ K) (F i)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  refine dominant K F e z hJ P fun x => ?_
  have h := congrArg (aeval x : MvPolynomial σ K →ₐ[K] K) hP
  rw [comp_aeval_apply, map_zero] at h
  simp only [aeval_eq_eval, eval_map] at h
  exact h

end Turns.Lift
