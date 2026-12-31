import Turns.ReversalProjectionRows
import Turns.ReversalProjectionMomentsOrders
import Turns.ReversalPolesScale
import Turns.ReversalProjectionMomentsFilteredLog

/-!
# Integral logarithm rows below twice the active degree

Each active axis requires a strictly negative phase exponent. In parameter
degree less than twice the active count, at least one exponent is therefore
−1. The Euler derivative with respect to that phase proves integrality
without dividing by the parameter degree. This includes the cubic row of
the two-axis sector at three, uniformly in the thermal order.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries RepeatDegree Finset

variable {R : Type*} [CommRing R] (S : Subring R)

theorem test_active {m n : ℕ} (r j : ℕ) (hm : m ≤ 3) (hn : n < 2 * m)
    (f : Phases (A R)) (hb : Bounded f n)
    (hu : ∀ k (e : Exponents), e.1 = -1 ∨ e.2.1 = -1 ∨ e.2.2 = -1 →
      coeff j (coeff k (f.coeff e)) ∈ S) :
    coeff j (test R⟦X⟧ m r f) ∈ S := by
  let w := channel R⟦X⟧ m
  change coeff j (coeff r (project f (w 0) (w 1) (w 2))) ∈ S
  rw [project, Finsupp.sum, map_sum, map_sum]
  refine S.sum_mem fun e he => ?_
  have hcost := hb e he
  unfold cost at hcost
  have hz (i : Fin 3) (d : ℤ) (hi : i.val < m) (hd : 0 ≤ d) : w i d = 0 := by
    simp [w, channel, hi, xi_eq, not_lt_of_ge hd]
  by_cases h1 : 0 ≤ e.1
  · rw [hz 0 _ (by change 0 < m; omega) h1]
    simp
  by_cases h2 : 2 ≤ m ∧ 0 ≤ e.2.1
  · rw [hz 1 _ (by change 1 < m; omega) h2.2]
    simp
  by_cases h3 : 3 ≤ m ∧ 0 ≤ e.2.2
  · rw [hz 2 _ (by change 2 < m; omega) h3.2]
    simp
  have hd : Safe S j (f.coeff e) 1 := fun k => by
    rw [one_mul]
    exact hu k e (by omega)
  simpa only [one_mul] using (((hd.step m 0 e.1).step m 1 e.2.1).step m 2 e.2.2) r

variable [Algebra ℚ R] {M B ρ ℓ p E q : R} (hM : M ∈ S) (hB : B ∈ S)
    (hρ : ρ ∈ S) (hℓ : ℓ ∈ S) (hp : p ∈ S) (hE : E ∈ S) (hq : q ∈ S)
include hM hB hρ hℓ hp hE hq

theorem piece_active_integral {m n : ℕ} (r j y : ℕ) (hm : m ≤ 3) (hn : n < 2 * m) :
    coeff y (piece M B ρ ℓ p E q m r n j) ∈ S := by
  rw [piece, coeff_transpose, projected, output, coeff_mk, coeff_transpose]
  let A := family M B ρ ℓ p E q
  have h := graded_integral S hM hB hρ hℓ hp hE hq
  apply test_active S r j hm hn _ (((graded_good A).log (graded_constant A)) y n)
  intro k e he
  have good (w : Exponents →+ ℤ) (hw : w e = -1) :
      coeff j (coeff k ((logSlice (graded A) y n).coeff e)) ∈ S := by
    have H := weighted_phase S (graded_constant _) h w y n k j e
    rw [hw, Int.cast_neg, Int.cast_one, neg_one_mul] at H
    simpa only [neg_neg] using S.neg_mem H
  rcases he with he|he|he
  · exact good ⟨⟨fun x => x.1,rfl⟩,fun _ _ => rfl⟩ he
  · exact good ⟨⟨fun x => x.2.1,rfl⟩,fun _ _ => rfl⟩ he
  · exact good ⟨⟨fun x => x.2.2,rfl⟩,fun _ _ => rfl⟩ he

theorem nonnegative_active_integral {m N : ℕ} (hm : m ≤ 3) (hn : N < 2 * m) :
    nonnegative M B ρ ℓ p E q N m ∈ psRing S := by
  intro y
  rw [coeff_nonnegative]
  refine S.sum_mem fun i hi => S.mul_mem (S.pow_mem hρ _) ?_
  have he := ((index_iff N i).mp hi).1
  exact piece_active_integral S hM hB hρ hℓ hp hE hq _ _ _ hm (by omega)
end Turns.Reversal.ProjectionMoments.Pole.Explicit

namespace Turns.Projection.Mixed
open PowerSeries Reversal.ProjectionMoments Reversal.Poles
open Pole Pole.Explicit Pole.Filtration

variable {R : Type*} [CommRing R] [Algebra ℚ R] (S : Subring R)

theorem row_integral {M B P E Q : R}
    (hM : M ∈ S) (hB : B ∈ S) (hP : P ∈ S) (hE : E ∈ S) (hQ : Q ∈ S)
    {m : ℕ} (hm : m ≤ 3) (i : Degree) (hn : i.1+i.2.1+i.2.2 < 2 * m) :
    row M B P E Q m i ∈ psRing S := by
  let S₃ := psRing (psRing (psRing S))
  have hC {a : R} (ha : a ∈ S) : C (C (C a)) ∈ S₃ :=
    c_mem (c_mem (c_mem ha))
  have hx : X ∈ S₃ := x_mem _
  have h : packed M B P E Q (i.1+i.2.1+i.2.2) m ∈ psRing S₃ :=
    nonnegative_active_integral S₃ (hC hM) (hC hB)
      (c_mem (c_mem (x_mem S)))
      (c_mem (x_mem (psRing S)))
      (S₃.mul_mem hx (hC hP)) (S₃.mul_mem hx (hC hE)) (S₃.mul_mem hx (hC hQ)) hm hn
  intro y
  rw [row, slice_coeff, slice_coeff, slice_coeff]
  exact h y i.1 i.2.1 i.2.2

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem row_three_integral (M B P E Q : integers K) :
    ∃ G : PowerSeries (integers K),
      PowerSeries.map (integers K).subtype G = row (M : K) B P E Q 2 (3,0,0) := by
  have hm := row_integral (integers K).toSubring (M := (M : K)) (B := (B : K))
    (P := (P : K)) (E := (E : K)) (Q := (Q : K))
    M.property B.property P.property E.property Q.property (m := 2) (by decide)
    (3,0,0) (by decide)
  refine ⟨mk fun n => ⟨_, mem_psRing.mp hm n⟩, ?_⟩
  ext1 i
  rw [coeff_map, coeff_mk]
  rfl
end Turns.Projection.Mixed
