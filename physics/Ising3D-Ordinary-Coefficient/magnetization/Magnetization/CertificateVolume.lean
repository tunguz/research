import Magnetization.CertificateComponents
import Magnetization.CertificateWeights
import Magnetization.CertificateDeletion
import Magnetization.CertificateGasModel

/-!
# Reduction of the inner zero-free disk to cubic cluster estimates

The graph need not be a torus. The finite sets on which we sum are occupied
components inside a larger volume with plus exterior. For the final corollary
the full graph is the finite volume.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Magnetization.Certificate.Outer Finset Real

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Counts and probability estimates needed for the component containing x.
The three functions in the last clause count non-root vertices with one,
two and three earlier neighbours, respectively. -/
def ClusterEstimates (A : Finset V) (x : V) : Prop :=
  let s := clusters G A x
  let m (T : Finset V) := T.card - 1
  let b (T : Finset V) := 3 * T.card - edgeCount G T
  (∀ j < 5, (s.filter (fun T ↦ m T = j)).card ≤ 6 ^ j * trees j) ∧
  (∀ T ∈ s, minBoundary (m T) ≤ b T) ∧
  ∃ n₁ n₂ n₃ : Finset V → ℕ,
    (∀ T ∈ s, 5 ≤ m T → m T = n₁ T + n₂ T + n₃ T ∧
      edgeCount G T = n₁ T + 2 * n₂ T + 3 * n₃ T) ∧
    (∑ T ∈ s.filter (fun T ↦ 5 ≤ m T), q ^ (2 * b T) *
      ((1 - q) ^ n₁ T * (1 - q ^ 2) ^ n₂ T * (1 - q ^ 3) ^ n₃ T)) ≤ 1

/-- The component induction with the graph polynomial and the numerical constants. -/
theorem inner_disk {z Y : ℂ} (hz : ‖z‖ ≤ exp (-F)) (hY : ‖Y‖ ≤ R)
    (hdeg : ∀ A : Finset V, ∀ i ∈ A, (nbr G A i).card ≤ 6)
    (hgraph : ∀ A : Finset V, ∀ x ∈ A, ClusterEstimates G A x)
    (A : Finset V) :
    volumeQ G z Y A ≠ 0 ∧ ∀ x ∈ A,
      ‖volumeQ G z Y A / volumeQ G z Y (A.erase x) - 1‖ ≤ δ := by
  refine nonvanishing_of_recursion (hz.trans inner_height.le) hY (volumeQ G z Y)
    (volumeQ_empty G z Y) (clusters G) (rest G) (fun S ↦ S.card - 1)
    (fun S ↦ 3 * S.card - edgeCount G S)
    (fun B x _ ↦ component_expansion G z Y B x (hdeg B)) ?_ ?_ A
  · intro B x _ S hS
    obtain ⟨hs, hx⟩ := (mem_clusters G).mp hS
    exact rest_size G (hdeg B) hs hx.1
  · intro B x hx
    obtain ⟨hc, hb, n₁, n₂, n₃, ho, hm⟩ := hgraph B x hx
    refine component_cost _ _ _ n₁ n₂ n₃ hc hb ?_ hm
    intro S hS hlarge
    obtain ⟨h1, h2⟩ := ho S hS hlarge
    have he := half_boundary G (hdeg B) ((mem_clusters G).mp hS).1
    refine ⟨h1, ?_⟩
    dsimp only at h1 hlarge ⊢
    omega

/-- Evaluation agrees with the imported bivariate polynomial even at Y = 0. -/
theorem volumeQ_eq_Qeval [Fintype V] (z Y : ℂ) : volumeQ G z Y univ = Qeval G z Y := by
  open Polynomial in
    rw [volumeQ, powerset_univ, Qeval, IsingGalois.Qpoly, Polynomial.map_sum, eval_finsetSum]
  refine sum_congr rfl fun T _ ↦ ?_
  open Polynomial in
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eval_mul, eval_C, eval_pow,
      eval_X, coe_eval₂RingHom, eval₂_pow, eval₂_X, edgeCount_eq_edgesIn, mul_comm]

theorem Qeval_ne_zero [Fintype V] {z Y : ℂ} (hz : ‖z‖ ≤ exp (-F)) (hY : ‖Y‖ ≤ R)
    (hdeg : ∀ i : V, (nbr G univ i).card ≤ 6)
    (hgraph : ∀ A : Finset V, ∀ x ∈ A, ClusterEstimates G A x) :
    Qeval G z Y ≠ 0 := by
  rw [← volumeQ_eq_Qeval]
  exact (inner_disk G hz hY (fun A i _ ↦ le_trans
    (card_le_card (filter_subset_filter _ (subset_univ A))) (hdeg i)) hgraph univ).1

end Magnetization.Certificate.Inner
