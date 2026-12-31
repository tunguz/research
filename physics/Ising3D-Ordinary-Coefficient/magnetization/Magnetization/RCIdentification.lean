import Magnetization.RCGhost
import Magnetization.RCLink
import Magnetization.BTest

/-!
# From current probabilities to observables in the spin law

The powers of two from the two spin sums cancel separately in each
component term. The law on a deleted graph is automatically zero for a
component touching a deleted site.
-/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

variable {V : Type} [DecidableEq V]

theorem pow_split {S A : Finset V} (hs : S ⊆ A) :
    (2 : ℝ) ^ A.card = 2 ^ S.card * 2 ^ (A \ S).card := by
  rw [← pow_add, Nat.add_comm, card_sdiff_add_card_eq_card hs]

/-- The internal ghost factor in the spin expansion equals the connected
mass of two vacua with the two normalized spin counts restored. -/
theorem U_eq_ghost (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (S : Finset V) :
    U E K h S = ghost E K h S / (2 ^ S.card) ^ 2 := by
  refine convolution_unique (U E K h) (fun S => ghost E K h S / (2 ^ S.card) ^ 2)
    (fun T => Z E K h (sites T) ^ 2) (pow_ne_zero 2 (Z_pos E hK hh _).ne') ?_ S
  intro A
  have hm (a : ℝ) (B : Finset V) : marg E K a B ∅ ∅ = part E K a B := by
    simp [marg, part]
  have hu := two_copy E K h A ∅ ∅ (empty_subset _)
  simp only [hm, part_neg, sdiff_empty, ← sq] at hu
  rw [← U_sum E hE hK hh]
  simp only [Z, Z_sites E hE hK hh, Z_full E hE hK hh, div_pow, hu, sum_div]
  refine sum_congr rfl fun T hT => ?_
  rw [pow_split (mem_powerset.mp hT), mul_pow, div_mul_div_comm]

/-- Normalization of a single ghost component, with possibly different
ambient graphs for the two vacua. -/
private theorem ghost_term (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A B S : Finset V)
    (ha : S ⊆ A) (hb : S ⊆ B) :
    U E K h S * Z E K h (sites (A \ S)) * Z E K h (sites (B \ S)) /
        (Z E K h (full A) * Z E K h (full B)) =
      ghost E K h S * part E K 0 (A \ S) * part E K 0 (B \ S) /
        (part E K h A * part E K h B) := by
  simp only [Z, Z_sites E hE hK hh, Z_full E hE hK hh, U_eq_ghost E hE hK hh,
    div_mul_div_comm, pow_split ha, pow_split hb]
  have hp := part_pos E K h A
  have hq := part_pos E K h B
  field_simp

theorem D_eq_miss (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) :
    D E K h A T = miss E K h A T := by
  rw [D_sum E hE hK hh, miss, sum_div, sum_div]
  refine sum_congr rfl fun S hs => ?_
  exact ghost_term E hE hK hh _ _ S ((mem_powerset.mp hs).trans sdiff_subset) (mem_powerset.mp hs)

theorem p_eq_ghostProbability (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A S : Finset V) :
    p E K h A S = ghostProbability E K h A S := by
  rw [ghostProbability]
  by_cases hs : S ⊆ A
  · rw [ite_eq_left hs, p_component E hK hh A S hs]
    simpa only [sq, mul_assoc] using ghost_term E hE hK hh A A S hs hs
  · exact (p_of_not_subset E hE K h A S hs).trans (ite_eq_right hs).symm

theorem p_sum (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) :
    ∑ S ∈ A.powerset, p E K h A S = 1 := by
  simp only [p_eq_ghostProbability E hE hK hh, ghostProbability_sum]

/-- The same random-current event is the affinity of the two ghost laws. -/
theorem D_affinity (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) :
    D E K h A T = ∑ S ∈ A.powerset, Real.sqrt (p E K h A S * p E K h (A \ T) S) := by
  simp only [D_eq_miss E hE hK hh, p_eq_ghostProbability E hE hK hh]
  exact miss_eq_affinity E hK hh A T

/-- Equation (two) for the actual ghost spin and the exact two-current law. -/
theorem two_copy_current (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T u : Finset V) (ht : T ⊆ A) :
    RC.ghostConditional E K h A T u 1 * RC.ghostConditional E K h A T u (-1) =
      ∑ S ∈ (A \ T).powerset, p E K h A S * law E K 0 (A \ S) T u ^ 2 := by
  simp only [conditional_plus E hE, conditional_minus E hE, p_eq_ghostProbability E hE hK hh]
  exact normalized_two_copy E K h A T u ht

theorem insertion_current (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T u : Finset V) (ht : T ⊆ A) :
    ghostPairInsertion E K h A T u =
      ∑ S ∈ (A \ T).powerset, p E K h A S * law E K 0 (A \ S) T u ^ 2 := by
  simp only [p_eq_ghostProbability E hE hK hh]
  exact insertion_two_copy E K h A T u ht

theorem D_le_affinity (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (ht : T ⊆ A) :
    D E K h A T ≤ ∑ u ∈ T.powerset,
      Real.sqrt (RC.ghostConditional E K h A T u 1 * RC.ghostConditional E K h A T u (-1)) := by
  simp only [D_eq_miss E hE hK hh, conditional_plus E hE, conditional_minus E hE]
  exact miss_le_spin_affinity E hK hh A T ht

/-- The local variance bound with the genuine missed-connection probability. -/
theorem D_variance_test (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (ht : T ⊆ A) (b : V → ℝ) :
    |∑ i ∈ T, b i * mean E K h A i| * D E K h A T ≤
      Real.sqrt (graphVariance E K h A (fun s => ∑ i ∈ T, b i * spin s i)) := by
  rw [D_eq_miss E hE hK hh]
  exact graph_variance_test E hK hh A T ht b

end Magnetization.RC
