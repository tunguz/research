import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The length-nine orbit congruence

On a nine-periodic set, an invariant summand need only vanish modulo
three at points of period three, and modulo nine at fixed points, for
the full sum to vanish modulo nine. At period one our short product
is itself a cube, which gives the extra precision.
-/

namespace Turns.CycleRow.Nine
open Function Finset

variable {α R : Type*} [CommRing R]

private theorem orbit_sum (g : α → α) (d : α → R) (s : Finset α)
    (hs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x ∈ s, g^[9] x = x)
    (hd : ∀ x ∈ s, d (g x) = d x)
    (ht : ∀ x ∈ s, g^[3] x = x → 3 ∣ d x)
    (ho : ∀ x ∈ s, g x = x → 9 ∣ d x) : 9 ∣ ∑ x ∈ s, d x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    have h9 : IsPeriodicPt g 9 x := hg x hx
    let n := minimalPeriod g x
    have hn : 0 < n := h9.minimalPeriod_pos (by decide)
    let t := (range n).image (fun i => g^[i] x)
    have hm (i : ℕ) : g^[i] x ∈ s ∧ d (g^[i] x) = d x := by
      induction i with
      | zero => exact ⟨hx, rfl⟩
      | succ i ih =>
        rw [iterate_succ_apply']
        exact ⟨hs _ ih.1, (hd _ ih.1).trans ih.2⟩
    have hmem (i : ℕ) : g^[i] x ∈ t :=
      mem_image.mpr ⟨i%n, mem_range.mpr (Nat.mod_lt _ hn), iterate_mod_minimalPeriod_eq⟩
    have hts : t ⊆ s := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact (hm i).1
    have hss : s \ t ⊂ s := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (hmem 0)
    have hst : ∀ y ∈ s \ t, g y ∈ s \ t := by
      intro y hy
      obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hs y hy, fun h => hno ?_⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp h
      have hh := hmem (8+i)
      rw [iterate_add_apply, hi, ← iterate_succ_apply, hg y hy] at hh
      exact hh
    have hsd := ih _ hss hst (fun y hy => hg y (mem_sdiff.mp hy).1)
      (fun y hy => hd y (mem_sdiff.mp hy).1) (fun y hy => ht y (mem_sdiff.mp hy).1)
      (fun y hy => ho y (mem_sdiff.mp hy).1)
    rw [← sum_sdiff hts]
    apply dvd_add hsd
    have he : ∑ y ∈ t, d y = (n : R) * d x := by
      unfold t
      rw [sum_image, sum_congr (s₂ := range n) rfl
        (fun i _ => (hm i).2), sum_const, card_range, nsmul_eq_mul]
      intro i hi j hj hij
      exact iterate_injOn_Iio_minimalPeriod (mem_range.mp hi) (mem_range.mp hj) hij
    rw [he]
    obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow Nat.prime_three (m := 2)).mp h9.minimalPeriod_dvd
    change n = _ at hk'
    rw [hk']
    interval_cases k
    · simpa using ho x hx (minimalPeriod_eq_one_iff_isFixedPt.mp hk')
    · obtain ⟨r,hr⟩ := ht x hx (isPeriodicPt_iff_minimalPeriod_dvd.mpr (by change n ∣ 3; rw [hk']; decide))
      exact ⟨r, by rw [hr]; norm_num; ring⟩
    · norm_num

theorem orbit_congr [DecidableEq α] (φ : R →+* R) (hφ : ∀ a, 3 ∣ a ^ 3 - φ a)
    (g : α → α) (d b : α → R) (s : Finset α)
    (hs : ∀ x ∈ s, g x ∈ s) (hg : ∀ x ∈ s, g^[9] x = x)
    (hd : ∀ x ∈ s, d (g x) = d x)
    (hb : ∀ x ∈ s, g^[3] x = x → b (g x) = b x)
    (ht : ∀ x ∈ s, g^[3] x = x → d x = b x ^ 3)
    (ho : ∀ x ∈ s, g x = x → ∃ a, b x = a ^ 3) :
    9 ∣ ∑ x ∈ s, d x - φ (∑ x ∈ s with g^[3] x = x, b x) := by
  rw [map_sum, sum_filter, ← sum_sub_distrib]
  apply orbit_sum g _ _ hs hg
  · intro x hx
    have iff_g : g^[3] (g x) = g x ↔ g^[3] x = x := by
      constructor
      · intro h
        have h' := congrArg (g^[8]) h
        rw [← iterate_succ_apply, ← iterate_add_apply, show 8 + (3 + 1) = 3+9 by decide,
          iterate_add_apply, hg x hx, ← iterate_succ_apply, hg x hx] at h'
        exact h'
      · exact fun h => (iterate_succ_apply g 3 x).symm.trans
          ((iterate_succ_apply' g 3 x).trans (congrArg g h))
    simp only [hd x hx, iff_g]
    split
    · next h => rw [hb x hx h]
    · rfl
  · intro x hx h
    rw [ht x hx h, ite_eq_left h]
    exact hφ _
  · intro x hx h
    have h3 : g^[3] x = x := by simp [iterate_succ_apply, h]
    obtain ⟨a,ha⟩ := ho x hx h
    obtain ⟨r,hr⟩ := hφ a
    rw [ht x hx h3, ite_eq_left h3,ha,map_pow, sub_eq_iff_eq_add.mp hr]
    exact ⟨3*r^3+3*r^2*φ a+r*φ a^2, by ring⟩

end Turns.CycleRow.Nine
