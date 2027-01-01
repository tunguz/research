import PerBase

/-! Projection between periodic cubes whose side lengths divide one another.
Counting translations of one fiber gives its cardinality without choosing a
rectangular set of representatives for the deck group. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {m n : ℕ}

/-- Coordinate reduction along the covering map. -/
def proj (d : n ∣ m) (y : T m) : T n :=
  fun i => ZMod.castHom d (ZMod n) (y i)

theorem proj_surjective (d : n ∣ m) : Function.Surjective (proj d) := by
  intro x
  choose y hy using fun i => ZMod.castHom_surjective d (x i)
  exact ⟨y, funext hy⟩

@[simp] theorem proj_embed (d : n ∣ m) (y : T m) (z : Site) :
    proj d (embed m y z) = embed n (proj d y) z := by
  funext i
  simp only [proj, embed, map_add, map_intCast]

theorem proj_add (d : n ∣ m) (y z : T m) :
    proj d (y + z) = proj d y + proj d z := by
  funext i
  exact map_add _ _ _

theorem proj_sub (d : n ∣ m) (y z : T m) :
    proj d (y - z) = proj d y - proj d z := by
  funext i
  exact map_sub _ _ _

variable [NeZero m]

/-- All the copies of the center of a patch in a covering torus. -/
def fiber (d : n ∣ m) (x : T n) : Finset (T m) :=
  Finset.univ.filter fun y => proj d y = x

@[simp] theorem mem_fiber {d : n ∣ m} {x : T n} {y : T m} :
    y ∈ fiber d x ↔ proj d y = x := by
  simp [fiber]

theorem card_fiber_eq (d : n ∣ m) (x x' : T n) :
    (fiber d x).card = (fiber d x').card := by
  obtain ⟨z, hz⟩ := proj_surjective d (x' - x)
  refine Finset.card_bij' (fun y _ => y + z) (fun y _ => y - z) ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_fiber, proj_add, mem_fiber.mp hy, hz, add_sub_cancel]
  · intro y hy
    rw [mem_fiber, proj_sub, mem_fiber.mp hy, hz, sub_sub_cancel]
  · intro y _
    exact add_sub_cancel_right _ _
  · intro y _
    exact sub_add_cancel _ _

theorem card_fiber [NeZero n] (d : n ∣ m) (x : T n) :
    (fiber d x).card = (m / n)^3 := by
  have hn : 0 < n := NeZero.pos n
  apply Nat.mul_left_cancel (show 0 < n^3 by positivity)
  calc
    n^3 * (fiber d x).card = ∑ _ : T n, (fiber d x).card := by simp
    _ = ∑ x' : T n, (fiber d x').card :=
      Finset.sum_congr rfl (fun x' _ => card_fiber_eq d x x')
    _ = m^3 := by
      unfold fiber
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    _ = n^3 * (m / n)^3 := by rw [mul_comm, ← mul_pow, Nat.div_mul_cancel d]

theorem card_fiber_mul [NeZero n] (k : ℕ) [NeZero (k*n)] (d : n ∣ k*n) (x : T n) :
    (fiber d x).card = k^3 := by
  rw [card_fiber, Nat.mul_div_cancel k (NeZero.pos n)]

end Ising3D.Per
