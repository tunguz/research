import Turns.ReversalDecayDenominator

/-!
# Coalescing mixed poles at the straight direction

For a polynomial-valued thermal series with denominator Q, taking any
parameter coefficient introduces only powers of Q evaluated at zero. The
induction is triangular on total degree. It allows repeated roots and
uses no inverse of a difference of two pole locations.
-/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open PowerSeries Decay
open scoped Polynomial

abbrev Vars (R : Type*) [CommRing R] := MvPolynomial (Fin 6) R
abbrev Mon := Fin 6 →₀ ℕ

variable {R : Type*} [CommRing R]

def pick (d : Mon) : (Vars R)⟦X⟧ →+ R⟦X⟧ where
  toFun f := mk fun n => (coeff n f).coeff d
  map_zero' := by ext1 n; rw [coeff_mk,map_zero]; rfl
  map_add' f g := by ext1 n; rw [coeff_mk,map_add,map_add,coeff_mk,coeff_mk]; rfl

theorem pick_coeff (d : Mon) (f : (Vars R)⟦X⟧) (n : ℕ) :
    coeff n (pick d f) = (coeff n f).coeff d := by
  change coeff n (mk (fun k => (coeff k f).coeff d)) = _
  rw [coeff_mk]

theorem pick_mul (d : Mon) (f g : (Vars R)⟦X⟧) :
    pick d (f*g) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d, pick ij.1 f * pick ij.2 g := by
  ext1 n
  simp only [pick_coeff,coeff_mul,MvPolynomial.coeff_sum,MvPolynomial.coeff_mul,map_sum]
  rw [Finset.sum_comm]

theorem pick_poly (d : Mon) (Q : (Vars R)[X]) :
    ∃ p : R[X], pick d (↑Q : (Vars R)⟦X⟧) = (↑p : R⟦X⟧) := by
  apply FiniteTail.polynomial
  exact ⟨Q.natDegree+1, fun n hn => by
    rw [pick_coeff,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt hn]
    rfl⟩

theorem pick_zero (Q : (Vars R)[X]) :
    pick 0 (↑Q : (Vars R)⟦X⟧) =
      (↑(Q.map MvPolynomial.constantCoeff) : R⟦X⟧) := by
  rw [Polynomial.polynomial_map_coe]
  ext1 n
  rw [pick_coeff,coeff_map]
  rfl

def size (d : Mon) := ∑ j, d j

theorem smaller {d : Mon} {ij : Mon × Mon} (h : ij ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d,0)) :
    size ij.1 < size d := by
  obtain ⟨hne,hij⟩ := Finset.mem_erase.mp h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  have hx : ij.2 ≠ 0 := by
    intro hz
    rw [hz,add_zero] at hij
    exact hne (Prod.ext hij hz)
  have hy : ∃ i, ij.2 i ≠ 0 := by
    by_contra! h
    exact hx (Finsupp.ext h)
  obtain ⟨i,hi⟩ := hy
  rw [←hij]
  unfold size
  simp only [Finsupp.add_apply,Finset.sum_add_distrib]
  exact Nat.lt_add_of_pos_right (Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i,Finset.mem_univ _,Nat.pos_of_ne_zero hi⟩)

theorem pick_local {A : R[X]} {Q : (Vars R)[X]} {f : (Vars R)⟦X⟧} {k : ℕ}
    (hQ : Q.map MvPolynomial.constantCoeff = A^k) (hf : Regular Q f) (d : Mon) :
    Localized A (pick d f) := by
  induction d using (measure size).wf.induction with
  | h d ih =>
    have hlow : Localized A (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d,0),
        pick ij.1 f * pick ij.2 (↑Q : (Vars R)⟦X⟧)) := by
      apply Localized.sum
      intro ij h
      obtain ⟨q,hq⟩ := pick_poly ij.2 Q
      rw [hq]
      exact (ih ij.1 (smaller h)).mul (Localized.polynomial _)
    obtain ⟨P,hP⟩ := hf
    obtain ⟨p,hp⟩ := pick_poly d P
    have ht := congrArg (pick d) hP
    rw [pick_mul,← Finset.add_sum_erase _ _
        (show (d,(0:Mon)) ∈ Finset.HasAntidiagonal.antidiagonal d by simp),hp] at ht
    dsimp only at ht
    rw [pick_zero,hQ,← eq_sub_iff_add_eq] at ht
    have hhi : Localized A (pick d f * ↑(A^k)) := by
      rw [ht,sub_eq_add_neg]
      exact (Localized.polynomial _).add hlow.neg
    obtain ⟨r,p,hp⟩ := hhi
    exact ⟨k+r,p,by rw [pow_add,Polynomial.coe_mul,← mul_assoc,hp]⟩

end Turns.Reversal.Straight.Taylor
