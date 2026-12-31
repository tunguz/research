import Turns.CycleBothGenerate
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Resolvents around a diagonal straight walk

We work with the logarithmic derivative to avoid dividing by a cycle
length. Every occurrence of a perturbation entry in the resolvent carries
one straight run. A final unweighted geometric factor is one plus a
multiple of a run. Modulo any ideal where the perturbation entries are
nilpotent the expansion terminates uniformly, in all degrees at once.
-/

noncomputable section
namespace Turns.CycleBoth
open PowerSeries
open Walk (Blocks Laurent State Ray Site symbol moment step)

variable {R : Type*} [CommRing R]

def shift (R : Type*) [CommRing R] (s : Ray) : (Laurent R)⟦X⟧ :=
  X * C (AddMonoidAlgebra.single (step s) 1)

theorem chain_eq (s : Ray) (a : R) :
    chain s a = shift R s * (1 + scalar a * chain s a) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [chain, shift, coeff_phase]
  | succ n =>
    rw [chain, coeff_phase, Decay.run_coeff_succ, shift, mul_assoc, coeff_succ_X_mul,
      coeff_C_mul, map_add]
    change _ = _ * (coeff n (1 : (Laurent R)⟦X⟧) +
      coeff n (C (AddMonoidAlgebra.single 0 a) * phase s (Decay.run a)))
    rw [coeff_C_mul, coeff_phase]
    cases n with
    | zero => simp
    | succ n =>
      rw [Decay.run_coeff_succ, coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        zero_add, one_mul, pow_succ', succ_nsmul, add_comm (step s)]

theorem shift_scalar (s : Ray) (a : R) :
    shift R s * scalar a = X * C (AddMonoidAlgebra.single (step s) a) := by
  change X * C (AddMonoidAlgebra.single (step s) 1) *
    C (AddMonoidAlgebra.single 0 a) = _
  rw [mul_assoc, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]

def resolvent (T : Blocks R) (i j : State) : (Laurent R)⟦X⟧ :=
  mk fun n => (symbol T ^ n) i j

theorem resolvent_eq (T : Blocks R) (i j : State) :
    resolvent T i j = (if i = j then 1 else 0) + shift R i.1 *
      ∑ k : State, scalar (T i.1 k.1 i.2 k.2) * resolvent T k j := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, shift_scalar, mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => by_cases h : i = j <;> simp [resolvent, Matrix.one_apply, h]
  | succ n =>
    rw [resolvent, coeff_mk, pow_succ', Matrix.mul_apply, map_add, map_sum]
    have hc : coeff (n+1) (if i = j then 1 else (0 : (Laurent R)⟦X⟧)) = 0 := by
      split <;> simp [coeff_one]
    rw [hc, zero_add]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_succ_X_mul, coeff_C_mul, resolvent, coeff_mk]
    rfl

def perturb (T : Blocks R) (a : State → R) (i j : State) : R :=
  T i.1 j.1 i.2 j.2 - if i = j then a i else 0

theorem resolvent_split (T : Blocks R) (a : State → R) (i j : State) :
    resolvent T i j =
      (if i = j then 1 + scalar (a i) * chain i.1 (a i) else 0) +
      chain i.1 (a i) * ∑ k : State, scalar (perturb T a i k) * resolvent T k j := by
  have hsum : (∑ k, scalar (perturb T a i k) * resolvent T k j) =
      (∑ k : State, scalar (T i.1 k.1 i.2 k.2) * resolvent T k j) -
        scalar (a i) * resolvent T i j := by
    simp only [perturb, map_sub, apply_ite (scalar (R := R)), map_zero, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hd : (if i = j then 1 + scalar (a i) * chain i.1 (a i) else
      (0 : (Laurent R)⟦X⟧)) =
      (1 + scalar (a i) * chain i.1 (a i)) * (if i = j then 1 else 0) := by
    split <;> simp
  rw [hsum, hd]
  have h := resolvent_eq T i j
  have e := chain_eq i.1 (a i)
  linear_combination (1 + scalar (a i) * chain i.1 (a i)) * h -
    (∑ k : State, scalar (T i.1 k.1 i.2 k.2) * resolvent T k j) * e

theorem Generated.sum {ι : Type*} (s : Finset ι) (f : ι → (Laurent R)⟦X⟧)
    (h : ∀ i, Generated (f i)) : Generated (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i) ih

/-- All powers of the *single* perturbation ideal work simultaneously
for all displacements and all coefficients, without division by a length. -/
theorem resolvent_approx (T : Blocks R) (a : State → R) (ha : ∀ i, IsUnit (a i))
    (J : Ideal (Laurent R)⟦X⟧) (hb : ∀ i j, scalar (perturb T a i j) ∈ J)
    (d : ℕ) (i j : State) :
    ∃ f : (Laurent R)⟦X⟧, Generated f ∧ resolvent T i j - f ∈ J ^ d := by
  induction d generalizing i with
  | zero => exact ⟨0, .zero, by simp⟩
  | succ d ih =>
    choose f hg he using ih
    refine ⟨(if i = j then 1 + scalar (a i) * chain i.1 (a i) else 0) +
      chain i.1 (a i) * ∑ k, scalar (perturb T a i k) * f k, ?_, ?_⟩
    · apply Generated.add
      · split
        · apply Generated.add .one
          apply Generated.scale
          simpa using Generated.run i.1 (a i) (ha i) .one
        · exact .zero
      · apply Generated.run _ _ (ha i)
        exact Generated.sum _ _ (fun k => .scale _ (hg k))
    · rw [resolvent_split T a i j, add_sub_add_left_eq_sub, ← mul_sub,
        ← Finset.sum_sub_distrib, pow_succ']
      apply Ideal.mul_mem_left
      refine (J * J ^ d).sum_mem fun k _ => ?_
      rw [← mul_sub]
      exact Ideal.mul_mem_mul (hb i k) (he k)

theorem resolvent_generated (T : Blocks R) (a : State → R) (ha : ∀ i, IsUnit (a i))
    (hb : ∀ i j, IsNilpotent (perturb T a i j)) (i j : State) :
    Generated (resolvent T i j) := by
  let b (p : State × State) := scalar (perturb T a p.1 p.2)
  let J : Ideal (Laurent R)⟦X⟧ := Ideal.span (Set.range b)
  have hJ : J ≤ (⊥ : Ideal (Laurent R)⟦X⟧).radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,rfl⟩
    obtain ⟨n,hn⟩ := (hb p.1 p.2).map scalar
    exact Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_bot.mpr hn⟩
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ
    (Submodule.fg_span (Set.finite_range b))
  have hin : ∀ i j, scalar (perturb T a i j) ∈ J :=
    fun i j => Ideal.subset_span (show scalar (perturb T a i j) ∈ Set.range b from ⟨(i,j),rfl⟩)
  obtain ⟨f,hf,he⟩ := resolvent_approx T a ha J hin d i j
  rwa [sub_eq_zero.mp (Ideal.mem_bot.mp (hd he))]

end Turns.CycleBoth
