import Magnetization.CopyLaw
import Magnetization.BTestSigns

/-!
# Ghost-component probabilities and tests by odd observables

The index `S` records the real sites in the ghost component. Including the
ghost is implicit, so `S = ∅` is allowed. The zero extension gives both
ghost laws the same domain after deleting the marked set.
-/

namespace Magnetization.SpinGraph
open Ising3D Finset
noncomputable section

variable {V : Type} [DecidableEq V]

/-- Probability weight of an exact ghost component in the two-copy expansion. -/
def ghostProbability (E : Finset (V × V)) (K h : ℝ) (A S : Finset V) : ℝ :=
  if S ⊆ A then ghost E K h S * part E K 0 (A \ S) ^ 2 / part E K h A ^ 2 else 0

theorem ghostProbability_nonneg (E : Finset (V × V)) {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (A S : Finset V) :
    0 ≤ ghostProbability E K h A S := by
  unfold ghostProbability
  split
  · exact div_nonneg (mul_nonneg (ghost_nn E hK hh S) (sq_nonneg _)) (sq_nonneg _)
  · exact le_rfl

theorem ghostProbability_sum (E : Finset (V × V)) (K h : ℝ) (A : Finset V) :
    ∑ S ∈ A.powerset, ghostProbability E K h A S = 1 := by
  have hm (a : ℝ) (B : Finset V) : marg E K a B ∅ ∅ = part E K a B := by
    simp [marg, part]
  have he := two_copy E K h A ∅ ∅ (empty_subset _)
  simp only [hm, part_neg, sdiff_empty, ← sq] at he
  calc
    _ = (∑ S ∈ A.powerset, ghost E K h S * part E K 0 (A \ S)^2) / part E K h A ^ 2 := by
      rw [sum_div]
      exact sum_congr rfl fun S hs => ite_eq_left (mem_powerset.mp hs)
    _ = 1 := by rw [← he, div_self (pow_ne_zero 2 (part_pos E K h A).ne')]

theorem miss_eq_restricted_affinity (E : Finset (V × V)) {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) :
    miss E K h A T = ∑ S ∈ (A \ T).powerset,
      Real.sqrt (ghostProbability E K h A S * ghostProbability E K h (A \ T) S) := by
  rw [miss, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  have hn := div_nonneg
    (mul_nonneg (mul_nonneg (ghost_nn E hK hh S) (part_pos E K 0 (A \ S)).le)
      (part_pos E K 0 ((A \ T) \ S)).le)
    (mul_nonneg (part_pos E K h A).le (part_pos E K h (A \ T)).le)
  rw [ghostProbability, ite_eq_left (hs.trans sdiff_subset), ghostProbability, ite_eq_left hs]
  refine (Real.sqrt_sq hn).symm.trans ?_
  congr 1
  ring

/-- Hellinger affinity on the full component space. The second probability
vanishes on every component meeting the marked set. -/
theorem miss_eq_affinity (E : Finset (V × V)) {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) :
    miss E K h A T = ∑ S ∈ A.powerset,
      Real.sqrt (ghostProbability E K h A S * ghostProbability E K h (A \ T) S) := by
  rw [miss_eq_restricted_affinity E hK hh A T]
  refine sum_subset (powerset_mono.mpr sdiff_subset) fun S _ hS => ?_
  rw [mem_powerset] at hS
  simp [ghostProbability, hS]

/-- Normalized identity (two) of Appendix A, for each common spin pinning. -/
theorem normalized_two_copy (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V)
    (ht : T ⊆ A) :
    law E K h A T u * law E K (-h) A T u =
      ∑ S ∈ (A \ T).powerset, ghostProbability E K h A S * law E K 0 (A \ S) T u ^ 2 := by
  rw [law, law, part_neg, div_mul_div_comm, two_copy E K h A T u ht, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have h₁ := part_pos E K h A
  have h₂ := part_pos E K 0 (A \ S)
  rw [law, ghostProbability, ite_eq_left ((mem_powerset.mp hS).trans sdiff_subset)]
  field_simp

/-- The same normalized identity with both ghost signs summed explicitly. -/
theorem insertion_two_copy (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V)
    (ht : T ⊆ A) :
    ghostPairInsertion E K h A T u =
      ∑ S ∈ (A \ T).powerset, ghostProbability E K h A S * law E K 0 (A \ S) T u ^ 2 :=
  (ghostPairInsertion_eq E K h A T u).trans (normalized_two_copy E K h A T u ht)

private theorem sum_pinned {α : Type} (A : Finset α) (f : α → ℝ) :
    (∑ i : ↥A, f i) = ∑ i ∈ A, f i := by
  conv_rhs => rw [← sum_attach, attach_eq_univ]

private def reversePins (T : Finset V) : ↥T.powerset ≃ ↥T.powerset where
  toFun u := ⟨T \ u.val, mem_powerset.mpr sdiff_subset⟩
  invFun u := ⟨T \ u.val, mem_powerset.mpr sdiff_subset⟩
  left_inv u := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp u.property))
  right_inv u := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp u.property))

private theorem spinLaw_total (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) :
    ∑ u : ↥T.powerset, law E K h A T u = 1 := by
  rw [sum_pinned T.powerset (law E K h A T)]
  have t := law_sum E K h A T (fun _ => 1)
  simp only [one_mul] at t
  exact t.trans (div_self (part_pos E K h A).ne')

private theorem spinLaw_nonneg (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) :
    0 ≤ law E K h A T u := by
  refine div_nonneg (sum_nonneg fun s _ => ?_) (part_pos E K h A).le
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The two-copy argument applies to every observable that changes sign
under spin reversal on the marked set. -/
def oddCopies (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A T : Finset V) (ht : T ⊆ A) (m : ℝ) (X : Finset V → ℝ)
    (hX : ∀ u ⊆ T, X (T \ u) = -X u) :
    TwoCopy (miss E K h A T) m (∑ u ∈ T.powerset, (m - X u)^2 * law E K h A T u) where
  U := ↥T.powerset
  S := ↥(A \ T).powerset
  p := fun s => ghostProbability E K h A s
  q := fun s => ghostProbability E K h (A \ T) s
  law := fun s u => law E K 0 (A \ s.val) T u
  plus := fun u => law E K h A T u
  minus := fun u => law E K (-h) A T u
  X := fun u => X u
  p_nn := fun s => ghostProbability_nonneg E hK hh A s
  q_nn := fun s => ghostProbability_nonneg E hK hh (A \ T) s
  plus_nn := fun u => spinLaw_nonneg E K h A T u
  minus_nn := fun u => spinLaw_nonneg E K (-h) A T u
  q_mass := (sum_pinned _ (ghostProbability E K h (A \ T))).trans
    (ghostProbability_sum E K h (A \ T))
  law_mass := fun s => spinLaw_total E K 0 (A \ s.val) T
  plus_mass := spinLaw_total E K h A T
  missed := (miss_eq_restricted_affinity E hK hh A T).trans
    (sum_pinned _ (fun S => Real.sqrt
      (ghostProbability E K h A S * ghostProbability E K h (A \ T) S))).symm
  two := fun u => (normalized_two_copy E K h A T u ht).trans
    (sum_pinned _ (fun S => ghostProbability E K h A S * law E K 0 (A \ S) T u ^ 2)).symm
  flip := reversePins T
  flip_law := fun u => (law_neg E K h A T u ht (mem_powerset.mp u.property)).symm
  flip_X := fun u => hX u (mem_powerset.mp u.property)
  variance := sum_pinned _ (fun u => (m - X u)^2 * law E K h A T u)

/-- The missed-connection probability is bounded by the affinity of
the two conditional spin laws on the marked set. -/
theorem miss_le_spin_affinity (E : Finset (V × V)) {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (ht : T ⊆ A) :
    miss E K h A T ≤ ∑ u ∈ T.powerset, Real.sqrt (law E K h A T u * law E K (-h) A T u) := by
  rw [← sum_pinned T.powerset (fun u => Real.sqrt (law E K h A T u * law E K (-h) A T u))]
  exact (oddCopies E hK hh A T ht 0 (fun _ => 0) (by simp)).affinity

end
end Magnetization.SpinGraph
