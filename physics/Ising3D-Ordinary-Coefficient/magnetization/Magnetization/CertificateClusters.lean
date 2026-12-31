import Magnetization.CertificateOrdering
import Magnetization.CertificateIsoperimetry
import Magnetization.CertificateCounts
import Magnetization.CertificateWitness
import Magnetization.CertificateRootCoefficient

/-!
# The cubic inner disk

Choosing a non-cut vertex of degree one to three allows induction on
the event that the open internal bonds connect the root to every site.
The components of the root for different sets are mutually exclusive.
Together these facts discharge the probability premise of the estimates
for large clusters. The size, edge, and small-cluster estimates complete
the proof for every finite subvolume of the cubic lattice.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Ising3D Magnetization.Certificate.Outer Finset Real

private def witness (n₁ n₂ n₃ : ℕ) : ℝ :=
  (1 - q) ^ n₁ * (1 - q ^ 2) ^ n₂ * (1 - q ^ 3) ^ n₃

/-- The factors count the number of earlier neighbours in the ordering
of a rooted connected set. Each internal edge is counted once. -/
theorem joined_lower {S : Finset Site} {x : Site} (hr : Rooted cubic x S) :
    ∃ n₁ n₂ n₃ : ℕ, S.card - 1 = n₁ + n₂ + n₃ ∧
      edgeCount cubic S = n₁ + 2 * n₂ + 3 * n₃ ∧
      (1 - q) ^ n₁ * (1 - q ^ 2) ^ n₂ * (1 - q ^ 3) ^ n₃ ≤
        mass (internal cubic S) (Joined x S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : 1 < S.card
    · obtain ⟨y, hy, _, ht, hdeg⟩ := removable_cubic hr hs
      obtain ⟨n₁, n₂, n₃, hc, he, hp⟩ := ih _ (erase_ssubset hy) ht
      let m := (nbr cubic (S.erase y) y).card
      have hm : 1 ≤ m ∧ m ≤ 3 := hdeg
      have he' : edgeCount cubic S = edgeCount cubic (S.erase y) + m := by
        simpa only [insert_erase hy] using
          edgeCount_insert cubic (S.erase y) y (notMem_erase y S)
      have hprob :
          witness n₁ n₂ n₃ * (1 - q ^ m) ≤ mass (internal cubic S) (Joined x S) := by
        have hq : 0 ≤ 1 - q ^ m :=
          sub_nonneg.mpr (pow_le_one₀ (by norm_num [q]) (by norm_num [q]))
        have hjoin := joined_insert cubic (x := x) (notMem_erase y S)
        rw [insert_erase hy] at hjoin
        exact (mul_le_mul_of_nonneg_right hp hq).trans hjoin
      have hcard := card_erase_add_one hy
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with h | h | h
      · refine ⟨n₁ + 1, n₂, n₃, by omega, by omega, ?_⟩
        refine le_trans (le_of_eq ?_) hprob
        rw [h, witness, pow_succ]
        ring
      · refine ⟨n₁, n₂ + 1, n₃, by omega, by omega, ?_⟩
        refine le_trans (le_of_eq ?_) hprob
        rw [h, witness, pow_succ _ n₂]
        ring
      · refine ⟨n₁, n₂, n₃ + 1, by omega, by omega, ?_⟩
        refine le_trans (le_of_eq ?_) hprob
        rw [h, witness, pow_succ _ n₃]
        ring
    · have hx := hr.1
      have hS : S = {x} := by
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
          (by rw [card_singleton]; omega)).symm
      subst S
      have hE : edgeCount cubic {x} = 0 := by
        have ht := edgeCount_twice cubic {x}
        simp [nbr, Finset.filter_singleton] at ht
        exact ht
      have he : Joined x {x} = (fun _ ↦ True) := by
        funext B
        exact propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨mem_singleton_self _, fun _ hu hx' _ ↦
          Subset.antisymm hu (singleton_subset_iff.mpr hx')⟩⟩
      exact ⟨0, 0, 0, by simp, by simp [hE], by simp [he, mass_all]⟩

/-- All combinatorial estimates used in the inner-disk argument, on the
actual cubic lattice. -/
theorem cubic_estimates (A : Finset Site) (x : Site) (_hx : x ∈ A) :
    ClusterEstimates cubic A x := by
  refine ⟨count_bound cubic A x (cubic_degree A), ?_, ?_⟩
  · intro S hS
    have hr := ((mem_clusters cubic).mp hS).2
    dsimp only
    rw [cubic_edges]
    exact minBoundary_cubic ⟨x, hr.1⟩
  · let s := clusters cubic A x
    have exists_counts (S : Finset Site) (hS : S ∈ s) :=
      joined_lower ((mem_clusters cubic).mp hS).2
    choose! n₁ n₂ n₃ hc he hp using exists_counts
    refine ⟨n₁, n₂, n₃, fun S hS _ ↦ ⟨hc _ hS, he _ hS⟩, ?_⟩
    let t := s.filter (fun S ↦ 5 ≤ S.card - 1)
    have hprob := mass_disjoint_le (internal cubic A) t (Event A x)
      (fun _ _ _ _ _ _ h h' ↦ h.unique h')
    refine (sum_le_sum ?_).trans hprob
    intro S hS
    have hs : S ∈ s := (mem_filter.mp hS).1
    have hsa := ((mem_clusters cubic).mp hs).1
    exact (mul_le_mul_of_nonneg_left (hp S hs)
      (pow_nonneg (by norm_num [q]) _)).trans (event_lower cubic x hsa (cubic_degree A))

/-- Nonvanishing with plus exterior, for every finite volume. -/
theorem cubic_inner_disk {z Y : ℂ} (hz : ‖z‖ ≤ exp (-F)) (hY : ‖Y‖ ≤ R)
    (A : Finset Site) :
    volumeQ cubic z Y A ≠ 0 ∧ ∀ x ∈ A,
      ‖volumeQ cubic z Y A / volumeQ cubic z Y (A.erase x) - 1‖ ≤ δ :=
  inner_disk cubic hz hY cubic_degree cubic_estimates A

/-- Pinned-site coefficients in arbitrary finite plus volumes. -/
theorem cubic_root_bound {Y : ℂ} (hY : ‖Y‖ ≤ R) (A : Finset Site) {x : Site} (hx : x ∈ A)
    (j : ℕ) : ‖Polynomial.eval₂ (Int.castRingHom ℂ) Y (localCoeff A x j)‖ ≤ exp (j * F) :=
  root_bound cubic_estimates hY A hx j

end Magnetization.Certificate.Inner
