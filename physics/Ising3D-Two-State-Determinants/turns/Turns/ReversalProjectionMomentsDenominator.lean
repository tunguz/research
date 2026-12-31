import Turns.ReversalProjectionMomentsRational
import Turns.ReversalDecayFactors

/-!
# The denominator at each of the four active-axis counts

The only input to the denominator calculation is a polynomial numerator
after multiplying by a power of the leading determinant. This is stated
for every numerator with a uniform bound on negative phase degree.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole

open PowerSeries Decay.PoleGroup
open scoped Polynomial

variable {R : Type*} [CommRing R] {m n r : ℕ} {P Q : PS R}

theorem Local.add (hp : Local m P) (hq : Local m Q) : Local m (P+Q) := by
  intro j; rw [map_add]; exact (hp j).add (hq j)

theorem Local.sub (hp : Local m P) (hq : Local m Q) : Local m (P-Q) := by
  intro j; rw [map_sub]; exact (hp j).sub (hq j)

theorem Local.mul (hp : Local m P) (hq : Bound 0 Q) : Local m (P*Q) := by
  classical
  intro j
  rw [coeff_mul]
  generalize Finset.antidiagonal j = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Centered.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hp _).mul (hq _)).add ih

theorem Bound.add (hp : Bound n P) (hq : Bound n Q) : Bound n (P+Q) := by
  intro j; rw [map_add]; exact (hp j).add (hq j)

theorem Bound.sub (hp : Bound n P) (hq : Bound n Q) : Bound n (P-Q) := by
  intro j; rw [map_sub]; exact bounded_sub (hp j) (hq j)

theorem bound_scalar (p : R⟦X⟧) : Bound 0 (PowerSeries.map (scalar R) p) := by
  intro j; rw [coeff_map]; exact cc _

structure Near (m : ℕ) (P : PS R) (p : R⟦X⟧) : Prop where
  bound : Bound 0 P
  localVar : Local m (PowerSeries.map (scalar R) p - P)

namespace Near
variable {p q : R⟦X⟧}

theorem add (hp : Near m P p) (hq : Near m Q q) : Near m (P+Q) (p+q) := by
  refine ⟨hp.bound.add hq.bound, ?_⟩
  rw [map_add, add_sub_add_comm]
  exact hp.localVar.add hq.localVar

theorem sub (hp : Near m P p) (hq : Near m Q q) : Near m (P-Q) (p-q) := by
  refine ⟨hp.bound.sub hq.bound, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact hp.localVar.sub hq.localVar

theorem mul (hp : Near m P p) (hq : Near m Q q) : Near m (P*Q) (p*q) := by
  refine ⟨hp.bound.mul hq.bound, ?_⟩
  rw [map_mul, show PowerSeries.map (scalar R) p * PowerSeries.map (scalar R) q - P*Q =
    (PowerSeries.map (scalar R) p - P)*Q +
    (PowerSeries.map (scalar R) q - Q)*PowerSeries.map (scalar R) p by ring]
  exact (hp.localVar.mul hq.bound).add (hq.localVar.mul (bound_scalar p))

theorem lift (p : R⟦X⟧) : Near m (PowerSeries.map (scalar R) p) p := by
  refine ⟨bound_scalar p, fun j => ?_⟩
  rw [sub_self,map_zero]
  exact Centered.zero

theorem phase (j : Fin 3) : Near m (C (V j) : PS R) (point R⟦X⟧ m j) := by
  have h : PowerSeries.map (scalar R) (point R⟦X⟧ m j) =
      C (const (point R⟦X⟧ m j)) := by
    change _ = C (AddMonoidAlgebra.singleZeroRingHom _)
    unfold point
    split
    · rw [map_zero, map_zero, map_zero]
    · rw [map_one, map_one, map_one]
  constructor
  · intro i
    rw [coeff_C]
    split
    · exact vc j
    · exact bounded_zero
  · intro i
    rw [h, ← map_sub, coeff_C]
    split
    · rw [← neg_sub]
      exact (Centered.var j).neg
    · exact Centered.zero

end Near

def leading (M B : R) : PS R :=
  star (C (scalar R M)) (C (scalar R B)) X (fun j => C (V j))

def D (M B : R) (m : ℕ) : R[X] :=
  if m = 0 then 1 else Decay.PoleGroup.factor (M-B)^(m-1) * Decay.PoleGroup.factor (M+↑(m-1)*B)

theorem leading_poly (M B : R) : Poly (leading M B) := by
  have h (j : Fin 3) : Poly (diag (C (scalar R M)) X (C (V j))) :=
    Poly.one.sub (((Poly.const _).mul Poly.X).mul (Poly.one.sub (Poly.const _)))
  have f (j : Fin 3) : Poly (axisFactor (C (scalar R M)) (C (scalar R B)) X (C (V j))) :=
    Poly.one.sub ((((Poly.const _).sub (Poly.const _)).mul Poly.X).mul (Poly.one.sub (Poly.const _)))
  let base := ((f 0).mul (f 1)).mul (f 2)
  exact ((base.add ((((h 0).sub (f 0)).mul (f 1)).mul (f 2))).add ((((h 1).sub (f 1)).mul (f 2)).mul (f 0))).add
    ((((h 2).sub (f 2)).mul (f 0)).mul (f 1))

theorem leading_near (M B : R) (hm : m ≤ 3) :
    Near m (leading M B) (D M B m : R⟦X⟧) := by
  have e : (D M B m : R⟦X⟧) = denominator (C M) (C B) X m := by
    unfold D denominator Decay.PoleGroup.factor
    rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega with rfl|rfl|rfl|rfl <;> norm_num
    rw [map_ofNat]
  have one : Near m (1 : PS R) 1 := by simpa using Near.lift (m := m) (1 : R⟦X⟧)
  have x : Near m (X : PS R) X := by simpa using Near.lift (m := m) (X : R⟦X⟧)
  have c (a : R) : Near m (C (scalar R a)) (C a) := by
    simpa using Near.lift (m := m) (C a)
  rw [e, ← star_point _ _ _ _ hm]
  have h (j : Fin 3) : Near m (diag (C (scalar R M)) X (C (V j)))
      (diag (C M) X (point R⟦X⟧ m j)) :=
    one.sub (((c M).mul x).mul (one.sub (Near.phase j)))
  have f (j : Fin 3) : Near m (axisFactor (C (scalar R M)) (C (scalar R B)) X (C (V j)))
      (axisFactor (C M) (C B) X (point R⟦X⟧ m j)) :=
    one.sub ((((c M).sub (c B)).mul x).mul (one.sub (Near.phase j)))
  let base := ((f 0).mul (f 1)).mul (f 2)
  exact ((base.add ((((h 0).sub (f 0)).mul (f 1)).mul (f 2))).add ((((h 1).sub (f 1)).mul (f 2)).mul (f 0))).add
    ((((h 2).sub (f 2)).mul (f 0)).mul (f 1))

theorem projected_regular (M B : R) (hm : m ≤ 3) (d : ℕ)
    (hP : Bound n P) (h : Poly (P * leading M B ^ d)) :
    Decay.Regular ((D M B m)^(3 * max (2*r) n + d + 1)) (output m r P) :=
  regular _ d hP (leading_near M B hm).bound (leading_poly M B)
    (leading_near M B hm).localVar h

end Turns.Reversal.ProjectionMoments.Pole
