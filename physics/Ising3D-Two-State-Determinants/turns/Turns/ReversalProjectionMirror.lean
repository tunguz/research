import Turns.ReversalDecaySplit
import Mathlib.Algebra.Polynomial.Reverse

/-!
# A proper fraction viewed from both ends

At zero the denominator has invertible constant coefficient.
At infinity its reflected polynomial has invertible constant coefficient.
All proofs retain the entire denominator, so reduction can merge poles.
-/

noncomputable section
namespace Turns.Projection

open scoped Polynomial PowerSeries
open Polynomial

variable {R : Type*} [CommRing R]

/-- Two expansions of the same proper fraction over A. -/
def Mirror (A : R[X]) (f g : R⟦X⟧) : Prop :=
  ∃ p : R[X], f * ↑A = ↑p ∧ p.degree < A.degree ∧
    g * ↑A.reverse = ↑(reflect A.natDegree p)

namespace Mirror
variable {A B : R[X]} {f g f' g' : R⟦X⟧}

theorem exists_of_proper (h : Decay.Proper A f) (ha : IsUnit A.leadingCoeff) :
    ∃ g, Mirror A f g := by
  obtain ⟨p,hp,hd⟩ := h
  have hu : IsUnit (↑A.reverse : R⟦X⟧) := by
    rwa [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe, coeff_zero_reverse]
  obtain ⟨d,hd'⟩ := hu.exists_right_inv
  exact ⟨↑(reflect A.natDegree p) * d,p,hp,hd,by rw [mul_assoc, mul_comm d, hd', mul_one]⟩

theorem constant_zero (h : Mirror A f g) (ha : IsUnit A.leadingCoeff) :
    PowerSeries.constantCoeff g = 0 := by
  obtain ⟨p,_,hd,he⟩ := h
  have hc := congrArg PowerSeries.constantCoeff he
  rw [map_mul, constantCoeff_coe, coeff_zero_reverse, constantCoeff_coe, coeff_reflect,
    revAt_zero, coeff_eq_zero_of_degree_lt (hd.trans_le degree_le_natDegree)] at hc
  exact ha.mul_left_eq_zero.mp hc

/-- Uniqueness uses only cross multiplication and the leading units. -/
theorem unique (h : Mirror A f g) (h' : Mirror B f g')
    (ha : IsUnit A.leadingCoeff) (hb : IsUnit B.leadingCoeff) :
    g = g' := by
  obtain ⟨p,hp,hd,he⟩ := h
  obtain ⟨q,hq,hd',he'⟩ := h'
  have hc : p * B = q * A := by
    rw [← coe_inj, coe_mul, coe_mul, ← hp, ← hq, mul_right_comm]
  have hcr := congrArg (reflect (A.natDegree + B.natDegree)) hc
  rw [reflect_mul p B (natDegree_le_natDegree hd.le) le_rfl, add_comm A.natDegree,
    reflect_mul q A (natDegree_le_natDegree hd'.le) le_rfl] at hcr
  have hu (T : R[X]) (ht : IsUnit T.leadingCoeff) : IsUnit (↑T.reverse : R⟦X⟧) := by
    rwa [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe, coeff_zero_reverse]
  apply (hu B hb).mul_right_cancel
  apply (hu A ha).mul_right_cancel
  rw [mul_right_comm g, he, he', ← coe_mul, ← coe_mul]
  exact congrArg (fun p : R[X] => (p : R⟦X⟧)) hcr

theorem left_zero (h : Mirror A f 0) (h0 : IsUnit (A.coeff 0)) :
    f = 0 := by
  obtain ⟨p,hp,_,he⟩ := h
  rw [zero_mul, eq_comm, coe_eq_zero_iff, reflect_eq_zero_iff] at he
  have hu : IsUnit (↑A : R⟦X⟧) := by
    rwa [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe]
  exact hu.mul_left_eq_zero.mp (by rw [hp, he, coe_zero])

variable [Nontrivial R]

theorem add (h : Mirror A f g) (h' : Mirror B f' g')
    (ha : IsUnit A.leadingCoeff) (hb : IsUnit B.leadingCoeff) :
    Mirror (A*B) (f+f') (g+g') := by
  obtain ⟨p,hp,hd,he⟩ := h
  obtain ⟨q,hq,hd',he'⟩ := h'
  have hn := (ha.mul hb).ne_zero
  refine ⟨p*B+A*q, by rw [coe_mul, add_mul, ← mul_assoc, hp, mul_left_comm f', hq,
    coe_add, coe_mul, coe_mul], ?_, ?_⟩
  · rw [degree_mul' hn]
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_mul_le _ _).trans_lt (WithBot.add_lt_add_right (ne_bot_of_gt hd') hd))
      ((degree_mul_le _ _).trans_lt (WithBot.add_lt_add_left (ne_bot_of_gt hd) hd')))
  · rw [reverse_mul hn, natDegree_mul' hn, reflect_add, reflect_mul p B
      (natDegree_le_natDegree hd.le) le_rfl, reflect_mul A q le_rfl
      (natDegree_le_natDegree hd'.le), coe_mul, add_mul, ← mul_assoc, he,
      mul_left_comm g', he', coe_add, coe_mul, coe_mul]
    rfl

theorem mul (h : Mirror A f g) (h' : Mirror B f' g')
    (ha : IsUnit A.leadingCoeff) (hb : IsUnit B.leadingCoeff) :
    Mirror (A*B) (f*f') (g*g') := by
  obtain ⟨p,hp,hd,he⟩ := h
  obtain ⟨q,hq,hd',he'⟩ := h'
  have hn := (ha.mul hb).ne_zero
  refine ⟨p*q, by rw [coe_mul, mul_mul_mul_comm,hp,hq,coe_mul], ?_, ?_⟩
  · rw [degree_mul' hn]
    exact (degree_mul_le _ _).trans_lt
      ((add_le_add_left hd.le _).trans_lt (WithBot.add_lt_add_left (ne_bot_of_gt hd) hd'))
  · rw [reverse_mul hn, natDegree_mul' hn, reflect_mul p q
      (natDegree_le_natDegree hd.le) (natDegree_le_natDegree hd'.le), coe_mul,
      mul_mul_mul_comm, he, he', coe_mul]
end Mirror
end Turns.Projection

namespace Turns.Projection.Mirror
open scoped Polynomial PowerSeries
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]
variable {A : R[X]} {f g : R⟦X⟧}

theorem map [Nontrivial S] (h : Mirror A f g) (ha : IsUnit A.leadingCoeff)
    (φ : R →+* S) :
    Mirror (A.map φ) (PowerSeries.map φ f) (PowerSeries.map φ g) := by
  obtain ⟨p,hp,hd,he⟩ := h
  have hr (q : R[X]) (n : ℕ) : (reflect n q).map φ = reflect n (q.map φ) := by
    ext; simp
  have hn : (A.map φ).natDegree = A.natDegree :=
    natDegree_eq_of_degree_eq (degree_map_eq_of_isUnit_leadingCoeff φ ha)
  refine ⟨p.map φ, by rw [polynomial_map_coe, ← map_mul, hp, polynomial_map_coe], ?_, ?_⟩
  · rw [degree_map_eq_of_isUnit_leadingCoeff φ ha]
    exact degree_map_le.trans_lt hd
  · unfold Polynomial.reverse at *
    rw [hn, ← hr, ← hr, polynomial_map_coe, ← map_mul, he, polynomial_map_coe]

theorem map_zero_iff (h : Mirror A f g) (ha : IsUnit A.leadingCoeff) (h0 : IsUnit (A.coeff 0))
    (φ : R →+* S) :
    PowerSeries.map φ f = 0 ↔ PowerSeries.map φ g = 0 := by
  cases subsingleton_or_nontrivial S
  · simp [Subsingleton.elim (PowerSeries.map φ f) 0, Subsingleton.elim (PowerSeries.map φ g) 0]
  have hm := h.map ha φ
  constructor
  · intro hz
    rw [hz] at hm
    have hu : IsUnit (A.map φ).leadingCoeff := by
      rw [leadingCoeff_map_eq_of_isUnit_leadingCoeff φ ha]
      exact ha.map φ
    have hnil : Mirror (A.map φ) 0 0 := by
      refine ⟨0, by simp, ?_, by simp⟩
      rw [degree_zero, bot_lt_iff_ne_bot, degree_ne_bot]
      exact fun hA => hu.ne_zero (by rw [hA,leadingCoeff_zero])
    exact hm.unique hnil hu hu
  · intro hz
    rw [hz] at hm
    exact hm.left_zero (by rw [coeff_map]; exact h0.map φ)

end Turns.Projection.Mirror
