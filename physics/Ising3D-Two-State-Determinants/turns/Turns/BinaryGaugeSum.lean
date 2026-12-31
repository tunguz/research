import Turns.BinaryGaugeBase

/-! # Reindexing the 96 independent turn entries -/

namespace Turns.Binary.Gauge

/-- A sum over pairs of states reduces to the turn coordinates when the
straight and reversal transitions have zero contribution. -/
theorem sum_turns {R : Type*} [CommRing R] (f : Walk.State → Walk.State → R)
    (h : ∀ i j : Walk.State, i.1 = j.1 ∨ Walk.rev i.1 = j.1 → f i j = 0) :
    ∑ i, ∑ j, f i j = ∑ j : Fin 96, f (Unit.a j) (Unit.b j) := by
  let e : Fin 96 → Walk.State × Walk.State := fun j => (Unit.a j, Unit.b j)
  have he : Function.LeftInverse (fun p => Unit.index p.1 p.2) e := Unit.index_ab
  rw [← Fintype.sum_prod_type (fun p : Walk.State × Walk.State => f p.1 p.2)]
  symm
  refine Fintype.sum_of_injective e he.injective _ _ ?_ (fun _ => rfl)
  rintro ⟨i, j⟩ hout
  apply h
  by_contra hne
  obtain ⟨hi, hj⟩ := Unit.ab_index i j (not_or.mp hne).1 (not_or.mp hne).2
  exact hout ⟨Unit.index i j, Prod.ext hi hj⟩

end Turns.Binary.Gauge
