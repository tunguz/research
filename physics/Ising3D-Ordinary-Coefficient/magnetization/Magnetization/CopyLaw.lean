import Magnetization.Hellinger
import Magnetization.SpinFlip
import Magnetization.PathVariance
import Magnetization.Ghost
import Magnetization.SpinPositive

/-!
# The spin-variance test for the finite Gibbs distribution

Normalize the ghost-component expansion to obtain the two distributions
in the affinity inequality. The marked spin observable is the empirical
average on a path, which may revisit a vertex.
-/

namespace Magnetization.SpinGraph
open Ising3D Finset

variable {V : Type} [DecidableEq V]

private theorem sum_on {α : Type} (A : Finset α) (f : α → ℝ) :
    (∑ i : ↥A, f i) = ∑ i ∈ A, f i := by
  conv_rhs => rw [← sum_attach, attach_eq_univ]

private def complementEquiv (T : Finset V) : ↥T.powerset ≃ ↥T.powerset where
  toFun u := ⟨T \ u.val, mem_powerset.mpr sdiff_subset⟩
  invFun u := ⟨T \ u.val, mem_powerset.mpr sdiff_subset⟩
  left_inv u := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp u.property))
  right_inv u := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powerset.mp u.property))

private theorem law_mass_one (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) :
    ∑ u : ↥T.powerset, law E K h A T u = 1 := by
  rw [sum_on T.powerset (law E K h A T)]
  have t := law_sum E K h A T (fun _ => 1)
  simp only [one_mul] at t
  exact t.trans (div_self (part_pos E K h A).ne')

private theorem law_nonneg (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) :
    0 ≤ law E K h A T u := by
  refine div_nonneg (sum_nonneg fun s _ => ?_) (part_pos E K h A).le
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private noncomputable def ghostLaw (E : Finset (V × V)) (K h : ℝ) (A S : Finset V) : ℝ :=
  ghost E K h S * part E K 0 (A \ S) ^ 2 / part E K h A ^ 2

private theorem ghostLaw_nonneg (E : Finset (V × V)) {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (A S : Finset V) :
    0 ≤ ghostLaw E K h A S :=
  div_nonneg (mul_nonneg (ghost_nn E hK hh _) (sq_nonneg _)) (sq_nonneg _)

private theorem ghostLaw_total (E : Finset (V × V)) (K h : ℝ) (A : Finset V) :
    ∑ S : ↥A.powerset, ghostLaw E K h A S = 1 := by
  have hm (h : ℝ) (B : Finset V) : marg E K h B ∅ ∅ = part E K h B := by
    simp [marg, part]
  have he := two_copy E K h A ∅ ∅ (empty_subset _)
  simp only [hm, part_neg, sdiff_empty, ← sq] at he
  rw [sum_on A.powerset (ghostLaw E K h A)]
  unfold ghostLaw
  rw [← Finset.sum_div, ← he, div_self (pow_ne_zero 2 (part_pos E K h A).ne')]

private theorem ghostLaw_missed (E : Finset (V × V)) {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) :
    miss E K h A T = ∑ S : ↥(A \ T).powerset,
      Real.sqrt (ghostLaw E K h A S * ghostLaw E K h (A \ T) S) := by
  rw [sum_on (A \ T).powerset
    (fun S => Real.sqrt (ghostLaw E K h A S * ghostLaw E K h (A \ T) S)), miss, Finset.sum_div]
  refine sum_congr rfl fun S _ => ?_
  have hn := div_nonneg
    (mul_nonneg (mul_nonneg (ghost_nn E hK hh S) (part_pos E K 0 (A \ S)).le)
      (part_pos E K 0 ((A \ T) \ S)).le)
    (mul_nonneg (part_pos E K h A).le (part_pos E K h (A \ T)).le)
  refine (Real.sqrt_sq hn).symm.trans ?_
  congr 1
  unfold ghostLaw
  ring

private theorem ghostLaw_two (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V)
    (ht : T ⊆ A) :
    law E K h A T u * law E K (-h) A T u =
      ∑ S : ↥(A \ T).powerset, ghostLaw E K h A S * law E K 0 (A \ S) T u ^ 2 := by
  rw [sum_on (A \ T).powerset (fun S => ghostLaw E K h A S * law E K 0 (A \ S) T u ^ 2),
    law, law, part_neg, div_mul_div_comm, two_copy E K h A T u ht, Finset.sum_div]
  refine sum_congr rfl fun S _ => ?_
  have h1 := part_pos E K h A
  have h2 := part_pos E K 0 (A \ S)
  rw [law, ghostLaw]
  field_simp

/-- The two-copy witness for the test by a path in a marked set. -/
theorem copy_law (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A T : Finset V) (ht : T ⊆ A) (m : ℝ) (hm : ∀ i ∈ A, mean E K h A i = m)
    (R : ℕ) (p : ℕ → V) (hp : ∀ i ∈ range (R + 1), p i ∈ T) :
    Nonempty (TwoCopy (miss E K h A T) m
      ((∑ i ∈ range (R + 1), ∑ j ∈ range (R + 1), cov E K h A (p i) (p j)) /
        ((R : ℝ) + 1) ^ 2)) := by
  refine ⟨{
    U := ↥T.powerset
    S := ↥(A \ T).powerset
    p := fun s => ghostLaw E K h A s
    q := fun s => ghostLaw E K h (A \ T) s
    law := fun s u => law E K 0 (A \ s.val) T u
    plus := fun u => law E K h A T u
    minus := fun u => law E K (-h) A T u
    X := fun u => (∑ i ∈ range (R + 1), spin u.val (p i)) / ((R : ℝ) + 1)
    p_nn := fun s => ghostLaw_nonneg E hK hh A s
    q_nn := fun s => ghostLaw_nonneg E hK hh (A \ T) s
    plus_nn := fun u => law_nonneg E K h A T u
    minus_nn := fun u => law_nonneg E K (-h) A T u
    q_mass := ghostLaw_total E K h (A \ T)
    law_mass := fun s => law_mass_one E K 0 (A \ s.val) T
    plus_mass := law_mass_one E K h A T
    missed := ghostLaw_missed E hK hh A T
    two := fun u => ghostLaw_two E K h A T u ht
    flip := complementEquiv T
    flip_law := fun u => (law_neg E K h A T u ht (mem_powerset.mp u.property)).symm
    flip_X := ?_
    variance := ?_
  }⟩
  · intro u
    change (∑ i ∈ range (R + 1), spin (T \ u.val) (p i)) / ((R : ℝ) + 1) = _
    rw [sum_congr rfl (fun i hi => siteField_spin_sdiff T u.val (hp i hi)),
      sum_neg_distrib, neg_div]
  · exact (sum_on T.powerset (fun u =>
      (m - (∑ i ∈ range (R + 1), spin u (p i)) / ((R : ℝ) + 1)) ^ 2 * law E K h A T u)).trans
        (path_variance E K h A T ht m hm R p hp)

end Magnetization.SpinGraph
