import Turns.PressureSubgraphMap
import Turns.PressureOrbit
import Turns.PressureSweepEval

/-!
# Rotation-fixed subgraphs counted by the edge sweep

Each row of the sweep labels one representative bond. The injectivity of
the row-to-bond map keeps parallel edges distinct, and the orbit labels
give the two endpoint incidences used in the parity test.
-/

namespace Turns.Pressure

open Ising3D Finset

/-- Count fixed subgraphs by testing the parity of the two labels of each edge. -/
theorem fixedCount_sweep (m : ℕ) (hm : m = 4 ∨ m = 5) (j : ℕ)
    [DecidablePred (Sweep.EvenSet (left m) (right m))] :
    fixedCount m j = ((((sweepEdges m).reverse.toFinset.powerset.filter
      (Sweep.EvenSet (left m) (right m))).filter (fun E ↦ E.card = 2 * j)).card : ℤ) := by
  classical
  rw [fixedCount_eq_reps, List.toFinset_reverse, ← sweepEdges_eq m hm]
  apply congrArg (fun k : ℕ ↦ (k : ℤ))
  refine subgraph_map _ srcBond srcBond_inj (fun F ↦ IsEvenSet (lift F))
    (Sweep.EvenSet (left m) (right m)) ?_ _
  intro F hF
  have hR : F.image srcBond ⊆ R m := by
    rw [← sweepEdges_eq m hm]
    exact image_subset_image hF
  have labels : ∀ x ∈ box (fun _ ↦ m), ∀ y ∈ box (fun _ ↦ m),
      orbitLabel m x = orbitLabel m y ↔
        x = y ∨ x = cycSite y ∨ x = cycSite (cycSite y) := by
    intro x hx y hy
    refine ⟨orbitLabel_inj m hm x y hx hy, ?_⟩
    rintro (rfl | rfl | rfl) <;> simp only [orbitLabel_rot]
  rw [even_lift_iff hR (orbitLabel m) labels]
  refine forall_congr' fun v ↦ ?_
  rw [sum_image srcBond_inj.injOn]
  rfl

end Turns.Pressure
