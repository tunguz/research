import Turns.CycleBothResolvent
import Turns.CyclicDescent
import Turns.EulerCyclic

/-!
# Exclusion of two unit straight labels

Each coefficient is the phase projection of a matrix resolvent. At fixed
precision its perturbation from the diagonal part is nilpotent entrywise.
After projection every entry has a rational expansion bounded at infinity.
Decay makes this expansion a polynomial, hence a constant. The result is
valid for every separated adic filtration and needs no ramification bound.
-/

noncomputable section
namespace Turns.CycleBoth

open PowerSeries Decay
open Walk (Blocks Laurent State Ray Site symbol moment step mapBlocks)

variable {R : Type*} [CommRing R]

def evenMoments (T : Blocks R) : R⟦X⟧ := mk (fun n => moment T (2*n))

theorem coeff_evenMoments (T : Blocks R) (n : ℕ) :
    coeff n (evenMoments T) = moment T (2*n) := coeff_mk _ _

theorem evenMoments_eq (T : Blocks R) :
    evenMoments T = ct (∑ i, resolvent T i i) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_evenMoments, coeff_ct, map_sum]
  simp only [moment, Matrix.trace, Matrix.diag_apply, resolvent, coeff_mk]

theorem evenMoments_bounded (T : Blocks R) (a : State → R)
    (ha : ∀ i, IsUnit (a i)) (hb : ∀ i j, IsNilpotent (perturb T a i j)) :
    BoundedAtInfinity (evenMoments T) := by
  rw [evenMoments_eq]
  exact (Generated.sum _ _ (fun i => resolvent_generated T a ha hb i i)).bounded

theorem evenMoments_map {S : Type*} [CommRing S] (φ : R →+* S) (T : Blocks R) :
    PowerSeries.map φ (evenMoments T) = evenMoments (mapBlocks φ T) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, coeff_evenMoments, coeff_evenMoments, Walk.map_moment]

theorem perturb_map {S : Type*} [CommRing S] (φ : R →+* S) (T : Blocks R)
    (a : State → R) (i j : State) :
    perturb (mapBlocks φ T) (φ ∘ a) i j = φ (perturb T a i j) := by
  simp only [perturb, mapBlocks, Matrix.map_apply, Function.comp_apply, map_sub]
  split <;> simp

theorem moment_zero (I : Ideal R) [IsHausdorff I R] (T : Blocks R) (a : State → R)
    (ha : ∀ i, IsUnit (a i)) (hb : ∀ i j, perturb T a i j ∈ I.radical)
    (hd : ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, moment T (2*n) ∈ I ^ d)
    (m : ℕ) (hm : 0 < m) : moment T (2*m) = 0 := by
  have hdec : Decays I (evenMoments T) := by simpa only [Decays, coeff_evenMoments]
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro d
  let π := Ideal.Quotient.mk (I ^ d)
  have hn : ∀ i j, IsNilpotent (perturb (mapBlocks π T) (π ∘ a) i j) := by
    intro i j
    rw [perturb_map]
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp (hb i j)
    refine ⟨k * d, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_mul]
    exact Ideal.pow_mem_pow hk _
  obtain ⟨p,q,he,hdeg,hu⟩ := evenMoments_bounded (mapBlocks π T) (π ∘ a)
    (fun i => (ha i).map π) hn
  have hft := hdec.reduce d
  rw [evenMoments_map] at hft
  have hz := constant_of_finiteTail hft he hdeg hu
  have hc := congrArg (coeff m) hz
  rw [coeff_evenMoments, coeff_C, ite_eq_right hm.ne'] at hc
  have h : π (moment T (2*m)) = π 0 := by rw [Walk.map_moment, hc, map_zero]
  simpa using! h

theorem model_small (I : Ideal R) (p : Fin 7 → R)
    (h : ∀ k : Fin 7, 2 ≤ k.val → p k ∈ I.radical) :
    ∀ i j, perturb (CyclicDescent.model p) (fun i => if i.2 = 0 then p 0 else p 1) i j ∈
      I.radical := by
  rintro ⟨u,k⟩ ⟨v,l⟩
  by_cases huv : u = v
  · subst v
    fin_cases k <;> fin_cases l <;> simp [perturb, CyclicDescent.model, Walk.rule]
  · have h₂ := h 2 (by decide)
    have h₃ := h 3 (by decide)
    have h₄ := h 4 (by decide)
    have h₅ := h 5 (by decide)
    have h₆ := h 6 (by decide)
    fin_cases k <;> fin_cases l <;>
      simp only [perturb, CyclicDescent.model, Walk.rule, Walk.cyclicTurns, huv, Prod.mk.injEq,
        false_and, ite_false, sub_zero] <;>
      split_ifs <;> simp [h₂,h₃,h₄,h₅,h₆]

theorem model_zero (I : Ideal R) [IsHausdorff I R] (p : Fin 7 → R)
    (ha : IsUnit (p 0)) (hb : IsUnit (p 1))
    (h : ∀ k : Fin 7, 2 ≤ k.val → p k ∈ I.radical)
    (hd : ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, moment (CyclicDescent.model p) (2*n) ∈ I ^ d) :
    moment (CyclicDescent.model p) 4 = 0 :=
  moment_zero I _ _ (fun i => by split <;> assumption) (model_small I p h) hd 2 (by decide)

/-- At any prime-three pole the pressure equations give all the decay
needed above, even with an arbitrary rational denominator. -/
theorem model_zero_of_pole [IsDomain R] [CharZero R]
    [IsHausdorff (Ideal.span {(3 : R)}) R] {s : R} {p : Fin 7 → R}
    (ha : IsUnit (p 0)) (hb : IsUnit (p 1))
    (h : ∀ k : Fin 7, 2 ≤ k.val → ∃ e : ℕ, (3 : R) ∣ p k ^ e)
    (hs : ∃ e : ℕ, (3 : R) ∣ s ^ e)
    (hm : Euler.PressureRows s (mk (fun n => if n = 0 then 0 else
        -moment (CyclicDescent.model p) n))) :
    moment (CyclicDescent.model p) 4 = 0 := by
  apply model_zero (Ideal.span {(3 : R)}) p ha hb
  · intro k hk
    simpa only [Ideal.mem_radical_iff, Ideal.mem_span_singleton] using h k hk
  obtain ⟨e,he⟩ := hs
  intro d
  obtain ⟨N,hN⟩ := hm.decay he d
  refine ⟨N+1,fun n hn => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hd := hN (2*n) (by omega)
  rwa [coeff_mk, ite_eq_right (by omega : 2 * n ≠ 0), dvd_neg] at hd

end Turns.CycleBoth
