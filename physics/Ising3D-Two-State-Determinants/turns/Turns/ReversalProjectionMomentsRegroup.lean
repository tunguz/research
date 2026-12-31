import Turns.ReversalProjectionMomentsTensor
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Regrouping after the second change of scale

The coefficient ring can retain the other parameters. An old term indexed
by weight j, power b of X and power t of ρ receives the extra power l of
a₀ from the phase functional. Its new exponents are (b-l,t-b+l).
For fixed output (a,r), the old ρ-degree is forced to be a+r. Even if
the functional has an infinite tail in l, only finitely many (j,l)
can contribute. The theorem uses only an upper bound on b.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments

open PowerSeries Finset
variable {R : Type*} [CommRing R]

theorem change_of_scale (a b : ℤ) (r t l : ℕ) :
    (b - l = a ∧ (t : ℤ) - b + l = r) ↔
    (0 ≤ a + r ∧ b = a + l ∧ t = (a + r).toNat) := by omega

/-- A weight-indexed family in the three independent Laurent phases. -/
structure Rows (R : Type*) [CommRing R] where
  upper : ℕ → ℤ
  row : ℕ → ℤ → ℕ → Phases R⟦X⟧
  weight : ∀ j b t, t < j → row j b t = 0
  degree : ∀ j b t, upper j < b → row j b t = 0
  cyclic : ∀ j b t, Symm (row j b t)

namespace Rows
abbrev Index := (_ : ℕ) × ℕ
variable (P : Rows R)

def window (a : ℤ) (r : ℕ) : Finset Index :=
  (range ((a + r).toNat + 1)).sigma fun j => range ((P.upper j - a).toNat + 1)

/-- A single summand of the (a,r) coefficient after projection G. -/
def part (G : Phases R⟦X⟧ → R⟦X⟧) (a : ℤ) (r : ℕ) (i : Index) : R :=
  if 0 ≤ a + r then
    coeff i.snd (G (P.row i.fst (a+i.snd) (a+r).toNat))
  else 0

def regroup (G : Phases R⟦X⟧ → R⟦X⟧) (a : ℤ) (r : ℕ) : R :=
  ∑ i ∈ P.window a r, P.part G a r i

theorem part_outside {G : Phases R⟦X⟧ → R⟦X⟧} (hG : G 0 = 0)
    (a : ℤ) (r : ℕ) (i : Index) (h : i ∉ P.window a r) : P.part G a r i = 0 := by
  simp only [window, mem_sigma, mem_range, not_and] at h
  rw [part]
  split
  · by_cases hj : (a+r).toNat < i.fst
    · rw [P.weight _ _ _ hj, hG, map_zero]
    have hl := h (by omega)
    have hd : P.upper i.fst < a + i.snd := by omega
    rw [P.degree _ _ _ hd, hG, map_zero]
  · rfl

theorem hasSum [TopologicalSpace R] {G : Phases R⟦X⟧ → R⟦X⟧} (hG : G 0 = 0)
    (a : ℤ) (r : ℕ) : HasSum (P.part G a r) (P.regroup G a r) :=
  hasSum_sum_of_ne_finset_zero (P.part_outside hG a r)

theorem lower_bound (G : Phases R⟦X⟧ → R⟦X⟧) (a : ℤ) (r : ℕ)
    (ha : a < -(r : ℤ)) : P.regroup G a r = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (show ¬ 0 ≤ a + r by omega)

def J (m : ℕ) := P.regroup (fun F => active (omegaSeries R) (xi R) F m)

def Full :=
  let s := fun j => omegaSeries R j + 2 * xi R j
  P.regroup (fun F => project F s s s)

theorem J_hasSum [TopologicalSpace R] (m : ℕ) (a : ℤ) (r : ℕ) :
    HasSum (P.part (fun F => active (omegaSeries R) (xi R) F m) a r) (P.J m a r) :=
  P.hasSum (by simp [active, project]) a r

theorem full_hasSum [TopologicalSpace R] (a : ℤ) (r : ℕ) :
    let s := fun j => omegaSeries R j + 2 * xi R j
    HasSum (P.part (fun F => project F s s s) a r) (P.Full a r) := by
  intro s
  exact P.hasSum (by simp [project]) a r

/-- The projection formula for every target pair, allowing negative Y-powers. -/
theorem formula (a : ℤ) (r : ℕ) :
    P.Full a r = P.J 0 a r + 6 * P.J 1 a r + 12 * P.J 2 a r + 8 * P.J 3 a r := by
  unfold Full J regroup
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold part
  split
  · have he := tensor (P.cyclic i.fst (a+i.snd) (a+r).toNat) (omegaSeries R) (xi R)
    simpa [active, coeff_ofNat_mul] using congrArg (coeff i.snd) he
  · ring

end Rows
end Turns.Reversal.ProjectionMoments
