import Magnetization.CertificateTheorem

/-! # Finite plus volumes in Sections 3 and 5

The complete lattice boundary includes bonds to exterior plus spins.
We state the two bounds in terms of the normalized activity coefficient,
so they also apply at its zeros without taking a logarithm.
-/

open Ising3D Magnetization.Certificate Magnetization.Certificate.Outer Real

namespace PaperAudit

/-- The activity polynomial uses half the complete edge boundary of each minus set. -/
theorem activity_eq_boundary (A : Finset Site) (z Y : ℂ) :
    (activity A Y).eval z = ∑ S ∈ A.powerset, z ^ S.card * Y ^ isoFld_half S := by
  rw [activity, Inner.boxQ_eval, Inner.volumeQ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Inner.cubic_edges, ← Inner.bonds_add_half, Nat.add_sub_cancel_left]

/-- At Y = 0 only the empty minus set contributes. -/
theorem activity_zero (A : Finset Site) (z : ℂ) : (activity A 0).eval z = 1 := by
  rw [activity_eq_boundary, Finset.sum_eq_single ∅]
  · simp [isoFld_half, lowT_bdry]
  · intro S _ h
    have hlow : 0 < Inner.minBoundary (S.card - 1) := by
      unfold Inner.minBoundary
      split <;> decide
    have he := hlow.trans_le (Inner.minBoundary_cubic (Finset.ne_empty_iff_nonempty.mp h))
    rw [← Inner.bonds_add_half, Nat.add_sub_cancel_left] at he
    rw [zero_pow he.ne', mul_zero]
  · simp

variable {A : Finset Site} {j : ℕ} {w : ℂ}

private lemma induced_frequency (A : Finset Site) (j : ℕ) (Y : ℂ) :
    (freq (Inner.cubic.induce (A : Set Site)) j).eval Y = frequency A j Y := by
  rw [freq_eval, induced_activity, mul_comm, ← div_eq_mul_inv,
    show Fintype.card (A : Set Site) = A.card from Fintype.card_coe A]
  rfl

/-- Lemma 5.1 on the closed inner disk. -/
theorem frequency_inner (hA : A.Nonempty) (hj : 0 < j) (hw : ‖w‖ ^ 2 ≤ 0.17) :
    ‖frequency A j (w ^ 2)‖ ≤ exp (j * 0.235) := by
  have hY : ‖w ^ 2‖ ≤ Inner.R := by rw [norm_pow]; exact hw
  have : Nonempty A := hA.to_subtype
  rw [← induced_frequency]
  exact freq_inner _ (fun z hz ↦ by
    rw [induced_Qeval]
    exact (Inner.cubic_inner_disk hz.le hY A).1) hj

/-- Lemma 5.2 on the upper unit semicircle, including both real endpoints. -/
theorem frequency_outer (hA : A.Nonempty) (hj : 0 < j) (hw : ‖w‖ = 1) (ha : 0 ≤ w.im) :
    ‖frequency A j (w ^ 2)‖ ≤ exp (j * L w.im) := by
  have : Nonempty A := hA.to_subtype
  have h := freq_outer (Inner.cubic.induce (A : Set Site))
    (induced_degree Inner.cubic A (Inner.cubic_degree A)) hj hw
  rwa [induced_frequency, abs_of_nonneg ha] at h

end PaperAudit

#print axioms PaperAudit.activity_eq_boundary
#print axioms PaperAudit.activity_zero
#print axioms PaperAudit.frequency_inner
#print axioms PaperAudit.frequency_outer
