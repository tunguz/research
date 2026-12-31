import Turns.PressureSweep

namespace Turns.Pressure
open Finset

/-- An injective relabeling preserves the number of admissible subsets of
each cardinality, provided admissibility agrees on all subsets of `G`. -/
theorem subgraph_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (r : α → β) (hr : Function.Injective r)
    (P : Finset β → Prop) [DecidablePred P] (Q : Finset α → Prop) [DecidablePred Q]
    (hPQ : ∀ F ⊆ G, P (F.image r) ↔ Q F) (j : ℕ) :
    (((G.image r).powerset.filter P).filter (fun E ↦ E.card = j)).card =
      ((G.powerset.filter Q).filter (fun E ↦ E.card = j)).card := by
  rw [powerset_image, filter_image, filter_image, card_image_of_injective _ (image_injective hr),
    filter_filter, filter_filter]
  apply congrArg Finset.card
  refine filter_congr fun F hF ↦ ?_
  rw [hPQ F (mem_powerset.mp hF), card_image_of_injective _ hr]

end Turns.Pressure
