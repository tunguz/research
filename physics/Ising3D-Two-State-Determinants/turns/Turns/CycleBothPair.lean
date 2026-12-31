import Turns.CycleBothPairBase

/-!
# Constant terms of independent straight runs on the three axes

An additional ray whose axis is missing from the rest contributes exactly
its zero-displacement part on multiplying by the rest. Pairing its two
orientations forces equal lengths on the two signs. Induction over the
axes then gives the product of the three Hadamard products.
-/
noncomputable section
namespace Turns.CycleBoth
open PowerSeries Finset
open Walk (Laurent Site Ray step)
open Decay (runs paired BoundedAtInfinity)

variable {R : Type*} [CommRing R]

private def offAxis (i : Fin 3) (f : (Laurent R)⟦X⟧) : Prop :=
  ∀ (n : ℕ) (v : Site), v i ≠ 0 → (coeff n f).coeff v = 0

private theorem offAxis_one (i : Fin 3) : offAxis i (1 : (Laurent R)⟦X⟧) := by
  intro n v hv
  have hv' : v ≠ 0 := fun h => hv (congrFun h i)
  rw [coeff_one]
  split <;> simp [AddMonoidAlgebra.one_def, hv']

private theorem offAxis_mul {i : Fin 3} {s : Ray} (hs : i ≠ s.1)
    (g : R⟦X⟧) {f : (Laurent R)⟦X⟧} (hf : offAxis i f) :
    offAxis i (phase s g * f) := by
  intro n v hv
  rw [coeff_mul, Walk.coeff_at_sum]
  refine sum_eq_zero fun x _ => ?_
  rw [coeff_phase, AddMonoidAlgebra.coeff_single_mul_apply, hf, mul_zero]
  simpa [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Walk.step, hs] using hv

private theorem pairTerm (i : Fin 3) (f g : R⟦X⟧) (u : (Laurent R)⟦X⟧) (hu : offAxis i u)
    (p q m : ℕ) (hpq : p ≠ q) :
    (coeff p (phase (i,true) f) * coeff q (phase (i,false) g) * coeff m u).coeff 0 = 0 := by
  rw [coeff_phase, coeff_phase, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_single_mul_apply, hu, mul_zero]
  simp [Walk.step]
  omega

private theorem pairTerm_eq (i : Fin 3) (f g : R⟦X⟧) (u : (Laurent R)⟦X⟧)
    (hu : offAxis i u) (p m : ℕ) :
    (coeff (2*p) (phase (i,true) f * phase (i,false) g) * coeff m u).coeff 0 =
      coeff p f * coeff p g * (coeff m u).coeff 0 := by
  rw [coeff_mul, sum_mul, Walk.coeff_at_sum,
    sum_eq_single_of_mem (p,p) (by rw [mem_antidiagonal]; dsimp; omega)]
  · have hstep : step (i,false) = -step (i,true) := by
      funext j
      by_cases hj : j = i <;> simp [Walk.step, hj]
    rw [coeff_phase, coeff_phase, AddMonoidAlgebra.single_mul_single,
      hstep, smul_neg, add_neg_cancel, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]
  · rintro ⟨a,b⟩ hab hne
    rw [mem_antidiagonal] at hab
    simp only [ne_eq, Prod.mk.injEq] at hne
    exact pairTerm i f g u hu _ _ _ (by dsimp at *; omega)

private theorem pair_ct (i : Fin 3) (A B : R⟦X⟧)
    (u : (Laurent R)⟦X⟧) (hu : offAxis i u) :
    ct ((phase (i,true) A * phase (i,false) B) * u) =
    mk (fun n => coeff n A * coeff n B) * ct u := by
  apply PowerSeries.ext
  intro n
  rw [coeff_ct, coeff_mul, Walk.coeff_at_sum, coeff_mul]
  rw [← sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 % 2 = 0)]
  · refine sum_bij' (fun x _ => (x.1 / 2, x.2 / 2)) (fun x _ => (2 * x.1, 2 * x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter] at *
      omega
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter] at *
      omega
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter, Prod.mk.injEq] at *
      omega
    · rintro ⟨a,b⟩ _
      simp
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter] at hab
      simp only [coeff_mk, coeff_ct]
      rw [show 2 * (b/2) = b by omega]
      have he := pairTerm_eq i A B u hu (a/2) b
      rw [show 2 * (a/2) = a by omega] at he
      exact he
  · rintro ⟨a,b⟩ _ h
    by_contra ha
    apply h
    rw [coeff_mul, sum_mul, Walk.coeff_at_sum]
    apply sum_eq_zero
    rintro ⟨p,q⟩ hpq
    rw [mem_antidiagonal] at hpq
    exact pairTerm i A B u hu _ _ _ (by dsimp at *; omega)

private def factor (A : Ray → R⟦X⟧) (i : Fin 3) : (Laurent R)⟦X⟧ :=
  phase (i,true) (A (i,true)) * phase (i,false) (A (i,false))

private theorem offAxis_prod (A : Ray → R⟦X⟧) (i : Fin 3) (s : Finset (Fin 3)) (hi : i ∉ s) :
    offAxis i (∏ j ∈ s, factor A j) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact offAxis_one i
  | @insert j s hj ih =>
    rw [prod_insert hj, factor, mul_assoc]
    simp only [mem_insert, not_or] at hi
    exact offAxis_mul hi.1 _ (offAxis_mul hi.1 _ (ih hi.2))

/-- The product of six ray factors projects to three diagonal series.
Each axis may use arbitrary formal series in its two orientations. -/
theorem phase_axes (A : Ray → R⟦X⟧) :
    ct (∏ s, phase s (A s)) =
      ∏ i, mk (fun n => coeff n (A (i,true)) * coeff n (A (i,false))) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  change ct (∏ i, factor A i) = _
  induction (univ : Finset (Fin 3)) using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    ext n
    by_cases hn : n = 0 <;> simp [coeff_ct, coeff_one, AddMonoidAlgebra.one_def, hn]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, factor, pair_ct _ _ _ _ (offAxis_prod A i s hi), ih]

theorem paired_axes (A : Ray → List R) :
    ct (∏ s, phase s (runs (A s))) =
      ∏ i, paired (A (i,true)) (A (i,false)) :=
  phase_axes (fun s => runs (A s))

theorem paired_bounded_axes (A : Ray → List R) (hA : ∀ s, ∀ a ∈ A s, IsUnit a) :
    BoundedAtInfinity (ct (∏ s, phase s (runs (A s)))) := by
  rw [paired_axes]
  exact BoundedAtInfinity.prod fun i _ => Decay.paired_bounded (hA _) (hA _)

end Turns.CycleBoth
