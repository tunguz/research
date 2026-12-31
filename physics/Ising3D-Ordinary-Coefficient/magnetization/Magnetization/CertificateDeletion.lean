import Magnetization.CertificateInner

/-!
# Nonvanishing under the component recursion

This argument is independent of the geometry of the cluster family. A cluster
has m + 1 vertices and 2b boundary edges. It leaves a subvolume obtained by
deleting at most m + 2b sites after deleting its root.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Finset Real

variable {V ι : Type*} [DecidableEq V]

private theorem deletion_chain (Q : Finset V → ℂ) (s t : Finset V) (ht : t ⊆ s)
    (h : ∀ u ⊆ s, ∀ x ∈ u, (1 - δ) * ‖Q (u.erase x)‖ ≤ ‖Q u‖) :
    (1 - δ) ^ (s.card - t.card) * ‖Q t‖ ≤ ‖Q s‖ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : t = s
    · simp [he]
    obtain ⟨x, hx, ht'⟩ := ssubset_iff_exists_subset_erase.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨ht, he⟩)
    have h' := ih (s.erase x) (erase_ssubset hx) ht'
      (fun u hu ↦ h u (hu.trans (erase_subset _ _)))
    rw [show s.card - t.card = (s.erase x).card - t.card + 1 by
      have := card_le_card ht'
      have := card_erase_add_one hx
      omega, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left h' (by norm_num [δ])).trans (h _ (by rfl) _ hx)

/-- Bound the activity and all the deletions for one component together. -/
lemma cluster_cost {z Y : ℂ} (hz : ‖z‖ ≤ z₀) (hY : ‖Y‖ ≤ R)
    (m b : ℕ) {u v : ℂ} (hdel : (1 - δ) ^ (m + 2 * b) * ‖u‖ ≤ ‖v‖) :
    ‖z ^ (m + 1) * Y ^ b * u‖ ≤ z₀ * (P ^ m * τ ^ (2 * b)) * ‖v‖ := by
  have hδ : 0 < 1 - δ := by norm_num [δ]
  have hP : 0 ≤ P := by norm_num [P, q]
  have hτ : 0 ≤ τ := div_nonneg (sqrt_nonneg _) hδ.le
  have hz' : 0 ≤ z₀ := (norm_nonneg _).trans hz
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ z₀ ^ (m + 1) * R ^ b * ‖u‖ := by gcongr
    _ = z₀ * (P ^ m * τ ^ (2 * b)) * ((1 - δ) ^ (m + 2 * b) * ‖u‖) := by
      rw [pow_mul τ, tau_sq, div_pow, pow_add (1 - δ), pow_mul (1 - δ), pow_succ z₀, z₀, mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdel (by positivity)

/-- Single-site deletion induction for the inner disk. The hypotheses are
the component expansion, the size bound on removed neighbourhoods, and
a bound on the sum of component weights (small and large combined). -/
theorem nonvanishing_of_recursion {z Y : ℂ} (hz : ‖z‖ ≤ z₀) (hY : ‖Y‖ ≤ R)
    (Q : Finset V → ℂ) (h0 : Q ∅ = 1) (clusters : Finset V → V → Finset ι)
    (rest : Finset V → ι → Finset V) (m b : ι → ℕ)
    (hrec : ∀ s x, x ∈ s → Q s - Q (s.erase x) =
      ∑ i ∈ clusters s x, z ^ (m i + 1) * Y ^ b i * Q (rest s i))
    (hsize : ∀ s x, x ∈ s → ∀ i ∈ clusters s x,
      rest s i ⊆ s.erase x ∧ (s.erase x).card ≤ (rest s i).card + m i + 2 * b i)
    (hcost : ∀ s x, x ∈ s → z₀ * (∑ i ∈ clusters s x, P ^ m i * τ ^ (2 * b i)) ≤ δ)
    (s : Finset V) :
    Q s ≠ 0 ∧ ∀ x ∈ s, ‖Q s / Q (s.erase x) - 1‖ ≤ δ := by
  have hδ : 0 < 1 - δ := by norm_num [δ]
  have hδ' : 1 - δ ≤ 1 := by norm_num [δ]
  have claim (A : Finset V) : Q A ≠ 0 ∧ ∀ x ∈ A,
      (1 - δ) * ‖Q (A.erase x)‖ ≤ ‖Q A‖ ∧
      ‖Q A - Q (A.erase x)‖ ≤ δ * ‖Q (A.erase x)‖ := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      have estimate (x : V) (hx : x ∈ A) :
          ‖Q A - Q (A.erase x)‖ ≤ δ * ‖Q (A.erase x)‖ := by
        rw [hrec A x hx]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ i ∈ clusters A x, z₀ * (P ^ m i * τ ^ (2 * b i)) * ‖Q (A.erase x)‖ := by
            refine sum_le_sum fun i hi ↦ ?_
            apply cluster_cost hz hY
            obtain ⟨ht, hm⟩ := hsize _ _ hx _ hi
            have hch := deletion_chain Q _ _ ht (fun u hu y hy ↦
              ((ih u (lt_of_le_of_lt hu (erase_ssubset hx))).2 y hy).1)
            exact le_trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hδ.le hδ' (by omega)) (norm_nonneg _)) hch
          _ ≤ _ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_right (hcost A x hx) (norm_nonneg _)
      have lower (x : V) (hx : x ∈ A) : (1 - δ) * ‖Q (A.erase x)‖ ≤ ‖Q A‖ := by
        have hb := norm_sub_norm_le (Q (A.erase x)) (Q A)
        rw [norm_sub_rev] at hb
        linarith only [hb, estimate x hx]
      refine ⟨?_, fun x hx ↦ ⟨lower x hx, estimate x hx⟩⟩
      rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · simp [h, h0]
      · have hpos := norm_pos_iff.mpr (ih _ (erase_ssubset hx)).1
        exact norm_pos_iff.mp ((mul_pos hδ hpos).trans_le (lower x hx))
  refine ⟨(claim s).1, fun x hx ↦ ?_⟩
  have hn := (claim (s.erase x)).1
  rw [div_sub_one hn, norm_div, div_le_iff₀ (norm_pos_iff.mpr hn)]
  exact ((claim s).2 x hx).2

end Magnetization.Certificate.Inner
