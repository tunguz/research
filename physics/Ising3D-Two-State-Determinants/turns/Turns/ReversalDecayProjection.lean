import Turns.DecayDerivative

/-!
# Integral separation of a cluster of poles

The pole denominators are kept *together*. The leading coefficient and
the constant coefficient of the chosen block are units. No such assumption
is made on the complementary denominator. In particular it can include
powers of the Taylor variable. Every argument works over rings with zero
divisors and hence at each positive finite precision.
-/

noncomputable section
namespace Turns.Decay
open scoped PowerSeries Polynomial
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Rational functions vanishing at infinity with denominator A. -/
def Proper (A : R[X]) (f : R⟦X⟧) : Prop :=
  ∃ p : R[X], f * ↑A = ↑p ∧ p.degree < A.degree

/-- A denominator B clears this Taylor series. -/
def Regular (B : R[X]) (f : R⟦X⟧) : Prop :=
  ∃ q : R[X], f * ↑B = ↑q

variable {A B : R[X]} {f g : R⟦X⟧}

theorem Proper.regular (h : Proper A f) : Regular A f := by
  obtain ⟨p,hp,_⟩ := h
  exact ⟨p,hp⟩

theorem Regular.polynomial (p : R[X]) : Regular A (↑p : R⟦X⟧) :=
  ⟨p * A, (coe_mul _ _).symm⟩

theorem Regular.zero (A : R[X]) : Regular A 0 := by
  simpa using (Regular.polynomial (A := A) 0)

theorem Regular.sub (hf : Regular A f) (hg : Regular A g) : Regular A (f-g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by rw [sub_mul,hp,hq,coe_sub]⟩

theorem Regular.mul (hf : Regular A f) (hg : Regular B g) : Regular (A*B) (f*g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by rw [coe_mul, mul_mul_mul_comm,hp,hq,coe_mul]⟩

theorem Regular.add (hf : Regular A f) (hg : Regular B g) : Regular (A*B) (f+g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*B + A*q, by rw [coe_mul, add_mul, ← mul_assoc, hp, mul_left_comm g, hq,
    coe_add, coe_mul, coe_mul]⟩

theorem Regular.map (h : Regular A f) (φ : R →+* S) :
    Regular (A.map φ) (PowerSeries.map φ f) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.map φ, by rw [polynomial_map_coe, ← map_mul, hp, polynomial_map_coe]⟩

theorem Proper.zero [Nontrivial R] (ha : IsUnit A.leadingCoeff) : Proper A 0 := by
  refine ⟨0, by simp, ?_⟩
  rw [degree_zero, bot_lt_iff_ne_bot, degree_ne_bot]
  exact fun h => ha.ne_zero (by rw [h,leadingCoeff_zero])

theorem Proper.neg (h : Proper A f) : Proper A (-f) := by
  obtain ⟨p,hp,hp'⟩ := h
  exact ⟨-p, by rw [neg_mul,hp,coe_neg], by rwa [degree_neg]⟩

theorem Proper.add (hf : Proper A f) (hg : Proper B g) (ha : IsUnit A.leadingCoeff)
    (hb : IsUnit B.leadingCoeff) : Proper (A*B) (f+g) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  have hA : A.degree ≠ ⊥ := ne_bot_of_gt hp'
  have hB : B.degree ≠ ⊥ := ne_bot_of_gt hq'
  have : Nontrivial R := by
    cases subsingleton_or_nontrivial R with
    | inl h => exact ((degree_ne_bot.mp hA) (Subsingleton.elim _ _)).elim
    | inr h => exact h
  refine ⟨p*B+A*q, by rw [coe_mul, add_mul, ← mul_assoc, hp, mul_left_comm g, hq,
    coe_add, coe_mul, coe_mul], ?_⟩
  rw [degree_mul' (ha.mul hb).ne_zero]
  exact (degree_add_le _ _).trans_lt (max_lt
    ((degree_mul_le _ _).trans_lt (WithBot.add_lt_add_right hB hp'))
    ((degree_mul_le _ _).trans_lt (WithBot.add_lt_add_left hA hq')))

theorem Proper.mul (hf : Proper A f) (hg : Proper B g) (ha : IsUnit A.leadingCoeff)
    (hb : IsUnit B.leadingCoeff) : Proper (A*B) (f*g) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  have hA : A.degree ≠ ⊥ := ne_bot_of_gt hp'
  have : Nontrivial R := by
    cases subsingleton_or_nontrivial R with
    | inl h => exact ((degree_ne_bot.mp hA) (Subsingleton.elim _ _)).elim
    | inr h => exact h
  refine ⟨p*q, by rw [coe_mul, mul_mul_mul_comm,hp,hq,coe_mul], ?_⟩
  rw [degree_mul' (ha.mul hb).ne_zero]
  exact (degree_mul_le _ _).trans_lt
    ((add_le_add_left hp'.le _).trans_lt (WithBot.add_lt_add_left hA hq'))

theorem Proper.map [Nontrivial S] (h : Proper A f) (ha : IsUnit A.leadingCoeff)
    (φ : R →+* S) : Proper (A.map φ) (PowerSeries.map φ f) := by
  obtain ⟨p,hp,hp'⟩ := h
  refine ⟨p.map φ, by rw [polynomial_map_coe, ← map_mul, hp, polynomial_map_coe], ?_⟩
  rw [degree_map_eq_of_isUnit_leadingCoeff φ ha]
  exact degree_map_le.trans_lt hp'

theorem Proper.zero_of_regular (hp : Proper A f) (hr : Regular B f)
    (hab : IsCoprime A B) (hu : IsUnit A.leadingCoeff) (h0 : IsUnit (A.coeff 0)) :
    f = 0 := by
  obtain ⟨p,hp,hlt⟩ := hp
  obtain ⟨q,hq⟩ := hr
  have he : p*B = q*A := by
    rw [← coe_inj,coe_mul,coe_mul,← hp,← hq,mul_right_comm]
  have hdiv : A ∣ p := hab.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left A q)
  have hf : IsUnit (A : R⟦X⟧) := by
    rwa [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe]
  obtain ⟨r,rfl⟩ := hdiv
  by_cases hr : r = 0
  · exact hf.mul_left_eq_zero.mp (by rw [hp, hr, mul_zero, coe_zero])
  have hne := mt hu.mul_right_eq_zero.mp (leadingCoeff_ne_zero.mpr hr)
  rw [degree_mul' hne, degree_eq_natDegree hr] at hlt
  exact (not_lt_of_ge (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (Nat.zero_le _))) hlt).elim

theorem exists_split [Nontrivial R] {F : R⟦X⟧} (h : Regular (A*B) F)
    (hab : IsCoprime A B) (hu : IsUnit A.leadingCoeff) (h0 : IsUnit (A.coeff 0)) :
    ∃ f g, F=f+g ∧ Proper A f ∧ Regular B g := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨a,b,hb⟩ := hab
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have hv' : v ≠ 0 := by rintro rfl; simp at hv
  let D := A * C v
  have hn : A.leadingCoeff * (C v).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_C,hv]; exact one_ne_zero
  have hd : D.degree = A.degree := by rw [show D = _ from rfl, degree_mul' hn,degree_C hv',add_zero]
  have hm : D.Monic := by
    change (A * C v).leadingCoeff = 1
    rw [leadingCoeff_mul' hn,leadingCoeff_C,hv]
  let r := (b*p) %ₘ D
  let u := (b*p) /ₘ D
  have hr : r.degree < A.degree := (degree_modByMonic_lt _ hm).trans_eq hd
  have hr' : r + A*C v*u = b*p := modByMonic_add_div _ _
  have hf : IsUnit (A : R⟦X⟧) := by
    rwa [PowerSeries.isUnit_iff_constantCoeff,constantCoeff_coe]
  obtain ⟨d,hd'⟩ := hf.exists_right_inv
  let f : R⟦X⟧ := d * ↑r
  have hfa : f*↑A = ↑r := by rw [mul_comm, show f = _ from rfl, ← mul_assoc,hd',one_mul]
  refine ⟨f,F-f,by abel,⟨r,hfa,hr⟩,a*p + C v*u*B,?_⟩
  have hrel : p - r*B = (a*p + C v*u*B)*A := by
    linear_combination -p*hb - B*hr'
  apply hf.mul_right_cancel
  rw [sub_mul,sub_mul,mul_assoc,mul_comm (B : R⟦X⟧),← coe_mul,hp,mul_right_comm f,hfa,
      ← coe_mul,← coe_mul, ← coe_sub,hrel]

end Turns.Decay
