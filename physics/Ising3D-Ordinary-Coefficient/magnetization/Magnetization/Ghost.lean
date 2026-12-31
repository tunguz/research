import Magnetization.Cluster
import Magnetization.SpinFactor
import Magnetization.GhostLocal

/-!
# Two replicas in opposite fields

Expand the field factors into seeds and the bonds into clusters reached
from these seeds. On each reached component the two spins are opposite,
so it misses the pinned set. The unreached region carries two independent
copies of the zero-field model.
-/

namespace Magnetization.SpinGraph

open Ising3D Finset
noncomputable section

variable {V : Type} [DecidableEq V]

private def seed (h : ℝ) (s t : Finset V) (i : V) :=
  Real.exp (h * (spin s i - spin t i)) - 1

private def bond (K : ℝ) (s t : Finset V) (e : V × V) :=
  Real.exp (K * (pair s e + pair t e)) - 1

private def reachedWeight (E : Finset (V × V)) (K h : ℝ) (S s t : Finset V) :=
  ∑ B ∈ S.powerset, ∑ F ∈ clusters E S B,
    (∏ i ∈ B, seed h s t i) * ∏ e ∈ F, bond K s t e

private theorem unexpanded (E : Finset (V × V)) (K : ℝ) (A s t : Finset V) :
    ∏ e ∈ edges E A, (1 + bond K s t e) =
      boltz E K 0 A s * boltz E K 0 A t := by
  have hc (x : ℝ) : 1 + (x - 1) = x := by ring
  simp only [bond, hc, ← Real.exp_sum, ← mul_sum, sum_add_distrib, boltz,
    zero_mul, add_zero, ← Real.exp_add]
  rw [mul_add]

private theorem boltz_expand (E : Finset (V × V)) (K h : ℝ) (A s t : Finset V) :
    boltz E K h A s * boltz E K (-h) A t =
      ∑ S ∈ A.powerset, reachedWeight E K h S s t *
        (boltz E K 0 (A \ S) s * boltz E K 0 (A \ S) t) := by
  classical
  have factor : boltz E K h A s * boltz E K (-h) A t =
      (∏ i ∈ A, (1 + seed h s t i)) * ∏ e ∈ edges E A, (1 + bond K s t e) := by
    have hc (x : ℝ) : 1 + (x - 1) = x := by ring
    rw [unexpanded]
    simp only [seed, hc, ← Real.exp_sum, ← mul_sum, sum_sub_distrib, boltz, ← Real.exp_add]
    congr 1
    ring
  rw [factor, prod_one_add, sum_mul]
  have expand (B : Finset V) (hB : B ∈ A.powerset) :=
    cluster_expansion E A B (mem_powerset.mp hB) (bond K s t)
  calc
    _ = ∑ B ∈ A.powerset, ∑ S ∈ A.powerset,
        ((∏ i ∈ B, seed h s t i) * ∑ F ∈ clusters E S B, ∏ e ∈ F, bond K s t e) *
          (boltz E K 0 (A \ S) s * boltz E K 0 (A \ S) t) := by
      refine sum_congr rfl fun B hB => ?_
      rw [expand B hB, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [unexpanded, mul_assoc]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S hS => ?_
      rw [← sum_mul]
      congr 1
      unfold reachedWeight
      simp only [← mul_sum]
      symm
      refine sum_subset (powerset_mono.mpr (mem_powerset.mp hS)) fun B _ hn => ?_
      rw [sum_eq_zero, mul_zero]
      intro F hF
      exact (hn (mem_powerset.mpr (mem_filter.mp hF).2.1)).elim

private theorem restrict_reached (E : Finset (V × V)) (K h : ℝ) {A S s t v w : Finset V}
    (hs : s ⊆ S) (ht : t ⊆ S) (hv : v ⊆ A \ S) (hw : w ⊆ A \ S) :
    reachedWeight E K h S (s ∪ v) (t ∪ w) = reachedWeight E K h S s t := by
  classical
  unfold reachedWeight
  refine sum_congr rfl fun B hB => sum_congr rfl fun F hF => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun i hi => ?_
    have hi' := mem_powerset.mp hB hi
    rw [seed, seed, spin_left hs hv hi', spin_left ht hw hi']
  · refine prod_congr rfl fun e he => ?_
    obtain ⟨_, hi, hj⟩ := mem_filter.mp (mem_powerset.mp (mem_filter.mp hF).1 he)
    simp only [bond, pair, spin_left hs hv hi, spin_left hs hv hj,
      spin_left ht hw hi, spin_left ht hw hj]

private theorem restrict_boltz (E : Finset (V × V)) (K : ℝ) {A S s v : Finset V}
    (hs : s ⊆ S) (hv : v ⊆ A \ S) :
    boltz E K 0 (A \ S) (s ∪ v) = boltz E K 0 (A \ S) v := by
  have hpair : ∑ e ∈ edges E (A \ S), pair (s ∪ v) e =
      ∑ e ∈ edges E (A \ S), pair v e := by
    refine sum_congr rfl fun e he => ?_
    obtain ⟨_, hi, hj⟩ := mem_filter.mp he
    simp only [pair, spin_right hs hv hi, spin_right hs hv hj]
  simp only [boltz, hpair, zero_mul]

private theorem reached_zero (E : Finset (V × V)) (K h : ℝ) {S s t : Finset V}
    (hs : s ⊆ S) (ht : t ⊆ S) (hn : t ≠ S \ s) :
    reachedWeight E K h S s t = 0 := by
  refine sum_eq_zero fun B _ => sum_eq_zero fun F hF => ?_
  exact (ghost_local E K h S B s t hs ht F hF).trans (ite_eq_right hn)

private theorem sum_reached (E : Finset (V × V)) (K h : ℝ) (S : Finset V) :
    (∑ s ∈ S.powerset, ∑ t ∈ S.powerset, reachedWeight E K h S s t) =
      ghost E K h S := by
  calc
    _ = ∑ s ∈ S.powerset, reachedWeight E K h S s (S \ s) := by
      refine sum_congr rfl fun s hs => sum_eq_single_of_mem _ (mem_powerset.mpr sdiff_subset) ?_
      exact fun t ht hn => reached_zero E K h (mem_powerset.mp hs) (mem_powerset.mp ht) hn
    _ = _ := by
      unfold reachedWeight ghost
      rw [sum_comm]
      refine sum_congr rfl fun B _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun F hF => sum_congr rfl fun s hs => ?_
      exact (ghost_local E K h S B s (S \ s) (mem_powerset.mp hs) sdiff_subset F hF).trans
        (ite_eq_left rfl)

private def piece (E : Finset (V × V)) (K h : ℝ) (A T u S s t : Finset V) : ℝ :=
  if s ∩ T = u ∧ t ∩ T = u then
    reachedWeight E K h S s t * (boltz E K 0 (A \ S) s * boltz E K 0 (A \ S) t)
  else 0

private theorem split_piece (E : Finset (V × V)) (K h : ℝ) (T u : Finset V)
    {A S s t v w : Finset V} (hS : S ⊆ A) (hs : s ⊆ S) (ht : t ⊆ S)
    (hv : v ⊆ A \ S) (hw : w ⊆ A \ S) :
    piece E K h A T u S (s ∪ v) (t ∪ w) =
      if S ∈ (A \ T).powerset then
        reachedWeight E K h S s t *
          ((if v ∩ T = u then boltz E K 0 (A \ S) v else 0) *
            (if w ∩ T = u then boltz E K 0 (A \ S) w else 0))
      else 0 := by
  rw [piece, restrict_reached E K h hs ht hv hw, restrict_boltz E K hs hv, restrict_boltz E K ht hw]
  by_cases hm : S ∈ (A \ T).powerset
  · have hr {x y : Finset V} (hx : x ⊆ S) : (x ∪ y) ∩ T = y ∩ T := by
      ext i
      have hn : i ∈ x → i ∉ T := fun hi => (mem_sdiff.mp (mem_powerset.mp hm (hx hi))).2
      simp only [mem_inter, mem_union]
      tauto
    rw [ite_eq_left hm, hr hs, hr ht]
    by_cases h₁ : v ∩ T = u <;> by_cases h₂ : w ∩ T = u <;> simp [h₁, h₂]
  rw [ite_eq_right hm]
  split
  · rename_i hpin
    have hn : t ≠ S \ s := by
      rintro rfl
      apply hm
      apply mem_powerset.mpr
      intro i hi
      refine mem_sdiff.mpr ⟨hS hi, fun hiT => ?_⟩
      have hn : i ∉ v := fun h => (mem_sdiff.mp (hv h)).2 hi
      have hn' : i ∉ w := fun h => (mem_sdiff.mp (hw h)).2 hi
      have he : i ∈ (s ∪ v) ∩ T ↔ i ∈ ((S \ s) ∪ w) ∩ T := by rw [hpin.1, hpin.2]
      simp only [mem_inter, mem_union, mem_sdiff, hi, hiT, hn, hn'] at he
      tauto
    rw [reached_zero E K h hs ht hn, zero_mul]
  · rfl

private theorem split_both {A S : Finset V} (hS : S ⊆ A) (f : Finset V → Finset V → ℝ) :
    (∑ s ∈ A.powerset, ∑ t ∈ A.powerset, f s t) =
      ∑ s ∈ S.powerset, ∑ t ∈ S.powerset,
        ∑ v ∈ (A \ S).powerset, ∑ w ∈ (A \ S).powerset, f (s ∪ v) (t ∪ w) := by
  rw [powerset_split hS]
  refine sum_congr rfl fun s _ => ?_
  symm
  rw [sum_comm]
  exact sum_congr rfl fun v _ => (powerset_split hS (f (s ∪ v))).symm

private theorem sum_piece (E : Finset (V × V)) (K h : ℝ) (A T u S : Finset V) (hS : S ⊆ A) :
    (∑ s ∈ A.powerset, ∑ t ∈ A.powerset, piece E K h A T u S s t) =
      if S ∈ (A \ T).powerset then ghost E K h S * (marg E K 0 (A \ S) T u) ^ 2 else 0 := by
  rw [split_both hS]
  by_cases hm : S ∈ (A \ T).powerset
  · rw [ite_eq_left hm, ← sum_reached, sq, marg, sum_mul_sum]
    rw [sum_mul]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_mul]
    refine sum_congr rfl fun t ht => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
    rw [split_piece E K h T u hS (mem_powerset.mp hs) (mem_powerset.mp ht)
      (mem_powerset.mp hv) (mem_powerset.mp hw), ite_eq_left hm]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun s hs => sum_eq_zero fun t ht =>
      sum_eq_zero fun v hv => sum_eq_zero fun w hw => ?_
    rw [split_piece E K h T u hS (mem_powerset.mp hs) (mem_powerset.mp ht)
      (mem_powerset.mp hv) (mem_powerset.mp hw), ite_eq_right hm]

/-- The two-replica identity for an arbitrary common pinning on the observed set. -/
theorem two_copy (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) (_ht : T ⊆ A) :
    marg E K h A T u * marg E K (-h) A T u =
      ∑ S ∈ (A \ T).powerset, ghost E K h S * (marg E K 0 (A \ S) T u) ^ 2 := by
  calc
    _ = ∑ s ∈ A.powerset, ∑ t ∈ A.powerset, ∑ S ∈ A.powerset,
        piece E K h A T u S s t := by
      rw [marg, marg, sum_mul_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      by_cases hs : s ∩ T = u <;> by_cases ht : t ∩ T = u <;> simp [piece, hs, ht, boltz_expand]
    _ = ∑ S ∈ A.powerset, ∑ s ∈ A.powerset, ∑ t ∈ A.powerset,
        piece E K h A T u S s t := by
      symm
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_comm
    _ = ∑ S ∈ A.powerset, if S ∈ (A \ T).powerset then
        ghost E K h S * (marg E K 0 (A \ S) T u) ^ 2 else 0 :=
      sum_congr rfl fun S hS => sum_piece E K h A T u S (mem_powerset.mp hS)
    _ = _ := by rw [sum_ite_mem, inter_eq_right.mpr (powerset_mono.mpr sdiff_subset)]

end
end Magnetization.SpinGraph
