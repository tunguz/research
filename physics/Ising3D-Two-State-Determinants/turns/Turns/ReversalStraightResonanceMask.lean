import Turns.ReversalStraightResonanceCut

/-!
# Removing active masks incompatible with the final exponents

The input uses the first k axes as active, with the binomial
multiplicity already included. Hence at a fixed marking the allowed
active masks are asymmetric. They are combined only after projection.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open Finset
open scoped Polynomial
variable {K : Type*} [Field K]

theorem Flat.numeral (i : Fin 3) (n : ℕ) : Flat i (n : Rep K[X]) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact Flat.zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add Flat.one

theorem Flat.frozenLog {i : Fin 3} (N : ℕ) {p q r : Option K}
    (a : i = 0 → p ≠ none) (b : i = 1 → q ≠ none) (c : i = 2 → r ≠ none) :
    Flat i (Frozen.frozenLog N p q r) := by
  exact (Flat.body _ (i:=i) (by simpa using a) (by simpa using b) (by simpa using c)).log _ _

theorem differences_absent (N : ℕ) (i : Fin 3) (k : ℕ) (hi : i.val < k) (hk : k ≤ 3) :
    Flat i (differences (K:=K) N k) := by
  interval_cases k
  · omega
  · apply (show Flat i (6 : Rep K[X]) by simpa using Flat.numeral (K:=K) i 6).mul
    have h : i = 0 := Fin.ext (by omega)
    exact (Flat.frozenLog _ (fun _ => by simp) (by simp [h]) (by simp [h])).sub
      (Flat.frozenLog _ (fun _ => by simp) (by simp [h]) (by simp [h]))
  · apply (show Flat i (12 : Rep K[X]) by simpa using Flat.numeral (K:=K) i 12).mul
    have h : i ≠ 2 := by omega
    have hp (a b : K) : Flat i (frozenLog N (some a) (some b) none) :=
      Flat.frozenLog _ (by simp) (by simp) (by simp [h])
    exact ((hp 0 0).sub (hp 0 1)).sub ((hp 1 0).sub (hp 1 1))
  · apply (show Flat i (8 : Rep K[X]) by simpa using Flat.numeral (K:=K) i 8).mul
    have hp (a b c : K) : Flat i (frozenLog N (some a) (some b) (some c)) :=
      Flat.frozenLog _ (by simp) (by simp) (by simp)
    have hp' (a b : K) := (hp a b 0).sub (hp a b 1)
    exact ((hp' 0 0).sub (hp' 0 1)).sub ((hp' 1 0).sub (hp' 1 1))

theorem partial_mask (N : ℕ) (t : Deg) (i : Fin 3) (hi : t.2.2 i < 0) :
    (fullRow K N).coeff t =
      (differences (K:=K) N 0 + (if i = 0 then 0 else differences N 1) +
        (if i = 2 then differences N 2 else 0)).coeff t := by
  have h3 := (differences_absent (K:=K) N i 3 (by omega) le_rfl).vanish hi
  have h2 (h : i ≠ 2) := (differences_absent (K:=K) N i 2 (by omega) (by decide)).vanish hi
  have h1 (h : i = 0) := (differences_absent (K:=K) N i 1 (by omega) (by decide)).vanish hi
  simp only [fullRow,sum_range_succ,range_zero,sum_empty,zero_add,AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,h3,add_zero]
  split_ifs <;> simp_all

open Tensor.Resonance
private theorem tri_swap {R : Type*} [CommRing R] (a b c d e f g h i : R) :
    Tensor.tri a b c d e f g h i = Tensor.tri b a c e d f g i h := by
  unfold Tensor.tri; ring

private theorem tri_rotate {R : Type*} [CommRing R] (a b c d e f g h i : R) :
    Tensor.tri a b c d e f g h i = Tensor.tri c a b f d e i g h := by
  unfold Tensor.tri; ring

theorem swap {R : Type*} [CommRing R] (D e V B q τ x a b c u v w : R) :
    core D e V B q τ x a b c u v w = core D e V B q τ x b a c v u w := by
  simp only [core]
  rw [tri_swap]
  congr 1 <;> ring

theorem rotate {R : Type*} [CommRing R] (D e V B q τ x a b c u v w : R) :
    core D e V B q τ x a b c u v w = core D e V B q τ x c a b w u v := by
  simp only [core]
  rw [tri_rotate]

theorem pole_map (p : Option K) (i : Fin 3) :
    pole i (p.map Polynomial.C) = unmarked i p := by
  cases p <;> rfl

theorem shift_map (p : Option K) :
    C (shift (p.map Polynomial.C)) = C (Polynomial.C (shift p)) := by
  cases p <;> simp [shift]

theorem C_zero : C (0 : K[X]) = 0 := by simp [C]

theorem frozen_pass (N : ℕ) (p q : Option K) :
    frozenLog N none p q = divided N (firstDet 0 1 2 p q) ∧
    frozenLog N p none q = divided N (firstDet 1 0 2 p q) ∧
    frozenLog N p q none = divided N (firstDet 2 0 1 p q) := by
  have h (i : Fin 3) : pole i (none : Option K[X]) = Mark.axis i (-1) := rfl
  have z : C (shift (none : Option K[X])) = 0 := C_zero
  simp only [frozenLog,frozen,Option.map_none,pole_map,shift_map,firstDet,h,z]
  refine ⟨trivial,?_,?_⟩
  · rw [swap]
  · rw [rotate]

theorem single_coeff (N : ℕ) {t : Deg} (i : Fin 3) (h : marked t.2.2 = {i}) :
    (fullRow K N).coeff t = (singleFixed K N i).coeff t := by
  have ht : t.2.2 i < 0 := (mem_filter.mp (show i ∈ marked t.2.2 by simp [h])).2
  rw [partial_mask N t i ht]
  have h0 (p q : Option K) := (frozen_pass N p q).1
  have h1 (p q : Option K) := (frozen_pass N p q).2.1
  have h2 (p q : Option K) := (frozen_pass N p q).2.2
  fin_cases i
  · simp [singleFixed,differences,h0]
  · simp [singleFixed,differences,delta,h1]
  · simp [singleFixed,differences,delta,h2]
