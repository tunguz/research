import Magnetization.Cluster
import Magnetization.SpinFactor
import Magnetization.SpinPositive

/-!
# Separating the component of a marked site

Expand each interaction as the sum of 1 and its active part. The bonds
connected to the first mark determine a set of vertices. The spin sum
outside this set remains a full Boltzmann sum. At zero field, spin reversal
kills the terms with the second mark outside. At positive field, retaining
the linear term inside the component gives the mass bound of Appendix A.
-/

namespace Magnetization.SpinGraph

open Ising3D Finset Classical

variable {V : Type} [DecidableEq V]

/-- At zero field the spin sum with a single mark vanishes. -/
theorem link_mean_zero (E : Finset (V × V)) (K : ℝ) (A : Finset V) (j : V)
    (hj : j ∈ A) : meanNum E K 0 A j = 0 := by
  have hs (s : Finset V) (x : V) (hx : x ∈ A) : spin (A \ s) x = -spin s x := by
    by_cases h : x ∈ s <;> simp [spin, hx, h]
  have hflip (s : Finset V) : boltz E K 0 A (A \ s) = boltz E K 0 A s := by
    have he : (∑ e ∈ edges E A, pair (A \ s) e) = ∑ e ∈ edges E A, pair s e := by
      refine sum_congr rfl fun e he => ?_
      have h := (mem_filter.mp he).2
      rw [pair, hs s _ h.1, hs s _ h.2, neg_mul_neg, pair]
    simp only [boltz, he, zero_mul]
  have hn : meanNum E K 0 A j = -meanNum E K 0 A j := by
    rw [meanNum, ← sum_neg_distrib]
    refine sum_bij' (fun s _ => A \ s) (fun s _ => A \ s)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
      (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
    intro s _
    rw [hs s j hj, hflip, neg_mul, neg_neg]
  linarith

private theorem rooted_boltz (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    (i : V) (hi : i ∈ A) (s : Finset V) :
    boltz E K h A s = ∑ T ∈ A.powerset, ∑ F ∈ clusters E T {i},
      active K s F * Real.exp (h * ∑ j ∈ T, spin s j) * boltz E K h (A \ T) s := by
  let f := fun e => Real.exp (K * pair s e) - 1
  have hp (U : Finset V) :
      (∏ e ∈ edges E U, (1 + f e)) = Real.exp (K * ∑ e ∈ edges E U, pair s e) := by
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun e _ => by unfold f; ring
  rw [boltz, Real.exp_add, ← hp, cluster_expansion E A {i} (singleton_subset_iff.mpr hi) f, sum_mul]
  refine sum_congr rfl fun T hT => ?_
  rw [hp, ← sum_sdiff (f := spin s) (mem_powerset.mp hT), mul_add, Real.exp_add,
    sum_mul, sum_mul]
  refine sum_congr rfl fun F _ => ?_
  rw [boltz, Real.exp_add]
  unfold active f
  ring

private theorem rooted_expansion (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    (i : V) (hi : i ∈ A) (g : Finset V → ℝ) :
    (∑ s ∈ A.powerset, g s * boltz E K h A s) =
      ∑ T ∈ A.powerset, ∑ F ∈ clusters E T {i}, ∑ u ∈ T.powerset, ∑ v ∈ (A \ T).powerset,
        g (u ∪ v) * active K u F * Real.exp (h * ∑ j ∈ T, spin u j) *
          boltz E K h (A \ T) v := by
  simp_rw [rooted_boltz E K h A i hi]
  simp only [mul_sum (s := A.powerset), mul_sum (s := clusters E _ {i})]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [sum_comm]
  refine sum_congr rfl fun F hF => ?_
  rw [powerset_split (mem_powerset.mp hT)]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  have hl (j : V) (hj : j ∈ T) := spin_left (mem_powerset.mp hu) (mem_powerset.mp hv) hj
  have hr (j : V) (hj : j ∈ A \ T) := spin_right (mem_powerset.mp hu) (mem_powerset.mp hv) hj
  have ha : active K (u ∪ v) F = active K u F := by
    refine prod_congr rfl fun e he => ?_
    have hin := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hF).1 he)).2
    rw [pair, hl _ hin.1, hl _ hin.2, pair]
  have hb : boltz E K h (A \ T) (u ∪ v) = boltz E K h (A \ T) v := by
    have he : (∑ e ∈ edges E (A \ T), pair (u ∪ v) e) =
        ∑ e ∈ edges E (A \ T), pair v e := by
      refine sum_congr rfl fun e he => ?_
      have hin := (mem_filter.mp he).2
      rw [pair, hr _ hin.1, hr _ hin.2, pair]
    rw [boltz, he, sum_congr rfl hr, boltz]
  rw [ha, hb, sum_congr rfl hl]
  ring

/-- The zero-field two-point numerator splits over the component
of the first mark. Only the components containing both marks contribute. -/
theorem link_sum (E : Finset (V × V)) (K : ℝ) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) :
    pairNum E K 0 A i j = ∑ T ∈ A.powerset,
      if j ∈ T then link E K T i j * part E K 0 (A \ T) else 0 := by
  rw [pairNum, rooted_expansion E K 0 A i hi (fun s => spin s i * spin s j)]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : j ∈ T
  · rw [ite_eq_left h, link, sum_mul]
    refine sum_congr rfl fun F hF => ?_
    have hit : i ∈ T := (mem_filter.mp hF).2.1 (mem_singleton_self _)
    rw [part, sum_mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [spin_left (mem_powerset.mp hu) (mem_powerset.mp hv) hit,
      spin_left (mem_powerset.mp hu) (mem_powerset.mp hv) h, zero_mul, Real.exp_zero, mul_one]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun F hF => sum_eq_zero fun u hu => ?_
    have hit : i ∈ T := (mem_filter.mp hF).2.1 (mem_singleton_self _)
    have hjt := mem_sdiff.mpr ⟨hj, h⟩
    calc
      _ = spin u i * active K u F * meanNum E K 0 (A \ T) j := by
        rw [meanNum, mul_sum (s := (A \ T).powerset)]
        refine sum_congr rfl fun v hv => ?_
        rw [spin_left (mem_powerset.mp hu) (mem_powerset.mp hv) hit,
          spin_right (mem_powerset.mp hu) (mem_powerset.mp hv) hjt, zero_mul, Real.exp_zero]
        ring
      _ = 0 := by rw [link_mean_zero E K _ _ hjt, mul_zero]

/-- Retain one field insertion in the marked component, leaving the
positive-field partition sum on its complement unchanged. -/
theorem link_mass (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A : Finset V) (i : V) (hi : i ∈ A) :
    h * (∑ T ∈ A.powerset, ∑ j ∈ T, link E K T i j * part E K h (A \ T)) ≤
      meanNum E K h A i := by
  rw [meanNum, rooted_expansion E K h A i hi (fun s => spin s i), mul_sum]
  refine sum_le_sum fun T _ => ?_
  rw [← sum_mul, ← mul_assoc]
  unfold link
  rw [sum_comm, mul_sum, sum_mul]
  refine sum_le_sum fun F hF => ?_
  have hit : i ∈ T := (mem_filter.mp hF).2.1 (mem_singleton_self _)
  refine (mul_le_mul_of_nonneg_right (active_mass hK hh T i F)
    (part_pos E K h (A \ T)).le).trans_eq ?_
  rw [part, sum_mul_sum]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [spin_left (mem_powerset.mp hu) (mem_powerset.mp hv) hit]

end Magnetization.SpinGraph
