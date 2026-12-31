import Turns.ReversalStraightTaylorPick
import Turns.ReversalProjectionRowMatch
import Turns.ReversalStraightSubstituteMark

/-!
# Expansion in the six independent straight coordinates

At a fixed triple of amplitudes take the active-axis sum with its actual
multiplicities, substitute ℓ = ℓ′ − 2q, and divide the logarithm by six
in characteristic zero. The apparent poles coalesce to 1-Y separately
at every parameter monomial. Expanding the rational coefficient as a
Laurent polynomial in τ therefore requires no ramification bound.
-/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open PowerSeries Decay Turns.Projection ProjectionMoments.Pole
open scoped Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

def den (B : R) := D 1 B 0 * D 1 B 1 * D 1 B 2 * D 1 B 3

theorem den_dvd (B : R) (m : ℕ) (hm : m ≤ 3) : D 1 B m ∣ den B := by
  unfold den
  interval_cases m
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · exact dvd_mul_left _ _

theorem enlarge {P Q : R[X]} {f : R⟦X⟧} (h : P ∣ Q) (hf : Localized P f) :
    Localized Q f := by
  obtain ⟨N,p,hp⟩ := hf
  obtain ⟨q,hq⟩ := pow_dvd_pow_of_dvd h N
  exact ⟨N,p*q,by rw [hq,Polynomial.coe_mul,← mul_assoc,hp,Polynomial.coe_mul]⟩

theorem den_zero :
    (den (MvPolynomial.X 3 : Vars R)).map MvPolynomial.constantCoeff =
      (1-Polynomial.X)^6 := by
  simp only [den,Polynomial.map_mul,ProjectionMoments.Pole.D_map,map_one,
    MvPolynomial.constantCoeff_X]
  simp [D,PoleGroup.factor]
  ring

def select (i : Mixed.Degree) : Vars R :=
  MvPolynomial.X 5 ^ i.2.1 * (MvPolynomial.X 2 - 2*MvPolynomial.X 4)^i.2.2

variable (K : Type*) [Field K] [CharZero K]

def face (i : Mixed.Degree) (m : ℕ) : (Vars K)⟦X⟧ :=
  Mixed.row 1 (MvPolynomial.X 3) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 4) m (i.1,i.2.2,i.2.1)

def combined (i : Mixed.Degree) :=
  total (face K i 0) (face K i 1) (face K i 2) (face K i 3)

theorem combined_local (i : Mixed.Degree) :
    Localized (den (MvPolynomial.X 3)) (combined K i) := by
  have hf : ∀ m ≤ 3, Localized (den (MvPolynomial.X 3)) (face K i m) :=
    fun m hm => enlarge (den_dvd _ m hm) (Mixed.row_local _ _ _ _ _ m hm _)
  have hn (n : ℕ) : Localized (den (MvPolynomial.X 3)) (n : (Vars K)⟦X⟧) := by
    rw [← map_natCast (PowerSeries.C (R := Vars K)),← Polynomial.coe_C]
    exact Localized.polynomial _
  unfold combined total
  exact (((hf 0 (by decide)).add ((hn 6).mul (hf 1 (by decide)))).add
    ((hn 12).mul (hf 2 (by decide)))).add ((hn 8).mul (hf 3 (by decide)))

def logRow (s : Finset Mixed.Degree) (d : Exp) : K⟦X⟧ :=
  ∑ i ∈ s, pick (Finsupp.equivFunOnFinite.symm d)
    (C (select i * MvPolynomial.C ((6:K)⁻¹)) * combined K i)

theorem log_local (s : Finset Mixed.Degree) (d : Exp) :
    Localized (1-Polynomial.X) (logRow K s d) := by
  apply Localized.sum
  intro i _
  have ha : Localized (den (MvPolynomial.X 3))
      (C (select i * MvPolynomial.C ((6:K)⁻¹))) := by
    rw [← Polynomial.coe_C]
    exact Localized.polynomial _
  obtain ⟨k,hk⟩ := ha.mul (combined_local K i)
  apply pick_local (k:=6*k) _ hk
  rw [Polynomial.map_pow,den_zero,pow_mul]

theorem log_exists (s : Finset Mixed.Degree) (d : Exp) :
    ∃ f : K[T;T⁻¹], Decay.expand f = logRow K s d := by
  obtain ⟨k,p,hp⟩ := log_local K s d
  apply Infinity.AtMost.realize (n := k)
  refine ⟨p,?_⟩
  rw [mul_comm]
  simpa only [Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X] using hp

def logLaurent (s : Finset Mixed.Degree) (d : Exp) :=
  (log_exists K s d).choose

theorem log_expand (s : Finset Mixed.Degree) (d : Exp) :
    Decay.expand (logLaurent K s d) = logRow K s d := (log_exists K s d).choose_spec

end Turns.Reversal.Straight.Taylor
