import Turns.WalkSpin
import Turns.CentralizerCube
import Turns.CentralizerSpin
import Turns.CubeSites
import Turns.CubeForm

/-!
# Rooted walk formula for spinor turns

Covariance under proper rotations makes every ray contribute equally to
the Laurent trace. This proves the factor of six in the rooted computation.
-/

noncomputable section

namespace Turns.Centralizer

open Cube
open Spin (chain)
open Walk (rule walkBlock moment)

variable {A C : Mat} {B : Walk.Blocks ℂ} {g : G} {R : GL₂}

private theorem different_axis {u v : Ray} (h : u ≠ v) (h' : Walk.rev u ≠ v) :
    u.1 ≠ v.1 := by
  rcases u with ⟨i,s⟩
  rcases v with ⟨j,t⟩
  intro hij
  change i = j at hij
  subst j
  cases s <;> cases t <;> simp [Walk.rev] at h h'

theorem ActsOn.intertwine_rule (h : ActsOn A C B g R) (u v : Ray) :
    (R : Mat) * rule A C B u v =
      rule A C B (rayPerm g u) (rayPerm g v) * (R : Mat) := by
  have hrev : Walk.rev (rayPerm g u) = rayPerm g (Walk.rev u) := (rotate_rev g u).symm
  simp only [rule, hrev, (rayPerm g).injective.eq_iff]
  split
  · exact h.straight.eq
  · rename_i huv
    split
    · exact h.reverse.eq
    · rename_i hrev'
      exact h.turn u v (different_axis huv hrev')

theorem ActsOn.intertwine_chain (h : ActsOn A C B g R) (u v : Ray) (zs : List Ray) :
    (R : Mat) * chain (rule A C B) u v zs =
      chain (rule A C B) (rayPerm g u) (rayPerm g v) (zs.map (rayPerm g)) * (R : Mat) := by
  induction zs generalizing u with
  | nil => exact h.intertwine_rule u v
  | cons z zs ih =>
    rw [chain, List.map_cons, chain, ← mul_assoc, h.intertwine_rule, mul_assoc, ih, mul_assoc]

theorem ActsOn.walkBlock_trace (h : ActsOn A C B g R) (u : Ray) (k : ℕ) :
    (walkBlock (rule A C B) k u u 0).trace =
      (walkBlock (rule A C B) k (rayPerm g u) (rayPerm g u) 0).trace := by
  apply Walk.walkBlock_trace_equiv (rayPerm g) (sitePerm g) (step_rayPerm g)
  intro zs
  rw [← Matrix.trace_units_conj R, h.intertwine_chain, Units.mul_inv_cancel_right]

private theorem ray_transitive (u v : Ray) : ∃ g : G, rayPerm g u = v := by
  have partner (w : Ray) : ∃ z : Ray, w.1 ≠ z.1 := by
    by_cases h : w.1 = 0
    · exact ⟨(1, true), by simp [h]⟩
    · exact ⟨(0, true), h⟩
  obtain ⟨u', hu⟩ := partner u
  obtain ⟨v', hv⟩ := partner v
  obtain ⟨g, ⟨hg,_⟩, _⟩ := rotate_existsUnique hu hv
  exact ⟨g, hg⟩

/-- Any covariant two-state model can be rooted at any one initial ray. -/
theorem moment_rooted (h : ∀ g, ∃ R, ActsOn A C B g R) (u : Ray) (k : ℕ) :
    moment (rule A C B) k = 6 * (walkBlock (rule A C B) k u u 0).trace := by
  have he (v : Ray) : (walkBlock (rule A C B) k v v 0).trace =
      (walkBlock (rule A C B) k u u 0).trace := by
    obtain ⟨g, hg⟩ := ray_transitive v u
    obtain ⟨R, hR⟩ := h g
    rw [hR.walkBlock_trace v k, hg]
  rw [Walk.moment_walkBlock]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num [Ray]

end Turns.Centralizer

namespace Turns.Spin

open Walk (moment walkBlock)

/-- Arbitrary spinor coefficients define a covariant family, including when
the scalar straight and return weights are both nonzero. -/
theorem actsOn_rule (a c b x y w : ℂ) (g : Cube.G) :
    ∃ R, Centralizer.ActsOn (a • (1 : Mat)) (c • (1 : Mat)) (turn b x y w) g R := by
  choose R hR using Centralizer.spin_local
  refine ⟨R g, ?_, ?_, fun u v _ => Cube.intertwine_turn R hR g u v b x y w⟩ <;>
    simp [Commute, SemiconjBy]

theorem moment_block_rooted (a b x y w : ℂ) (u : Ray) (k : ℕ) :
    moment (block a b x y w) k = 6 * (walkBlock (block a b x y w) k u u 0).trace := by
  simpa only [zero_smul, rule_eq_block] using
    Centralizer.moment_rooted (actsOn_rule a 0 b x y w) u k

/-- In the checker's normalization `Sₖ` is half the trace for initial ray `+1`. -/
theorem reduced_rooted (a m n d : ℂ) (k : ℕ) :
    moment (reduced a m n d) k / 12 =
      (walkBlock (reduced a m n d) k (0, true) (0, true) 0).trace / 2 := by
  unfold reduced
  rw [moment_block_rooted _ _ _ _ _ (0, true)]
  ring

end Turns.Spin
