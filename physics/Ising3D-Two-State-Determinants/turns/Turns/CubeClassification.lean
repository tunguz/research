import Turns.CubeMatrix
import Turns.CubeBasis
import Turns.CubeFamilies
import Turns.CentralizerFaithful

/-!
# Classification of common internal actions under proper cubic rotations

Only the existence of one simultaneous implementing matrix for each rotation
is assumed.  The three normal forms have the same moment sequence as the
original walk, with no conditions on singular transition blocks.
-/

namespace Turns.Cube

open Centralizer
open scoped Matrix
open Matrix (ProjGenLinGroup)
open Walk (rule cyclicTurns Matches step)

variable {A C : Mat} {B : Ray → Ray → Mat}

theorem perpendicular_iff :
    ∀ u v : Ray, step u ⬝ᵥ step v = 0 ↔ u.1 ≠ v.1 := by
  decide +kernel

private theorem step_injective : Function.Injective step := by
  change ∀ ⦃u v : Ray⦄, step u = step v → u = v
  decide +kernel

/-- The rotation quantifier on body diagonals is equivalent to the original
simultaneous conjugation equations on signed lattice directions. -/
theorem matrix_action_iff :
    (∀ g : G, ∃ R : GL₂, ActsOn A C B g R) ↔
    ∀ M : Mat₃, Mᵀ * M = 1 → M.det = 1 → ∃ R : GL₂,
      (R : Mat) * A * ↑R⁻¹ = A ∧ (R : Mat) * C * ↑R⁻¹ = C ∧
      ∀ u v u' v' : Ray, step u ⬝ᵥ step v = 0 →
        M *ᵥ step u = step u' → M *ᵥ step v = step v' →
        (R : Mat) * B u v * ↑R⁻¹ = B u' v' := by
  constructor
  · intro ha M ho hd
    obtain ⟨g, rfl, _⟩ := (matrix_iff M).mp ⟨ho, hd⟩
    obtain ⟨R, hR⟩ := ha g
    refine ⟨R, ?_, ?_, ?_⟩
    · rw [hR.straight.eq, Units.mul_inv_cancel_right]
    · rw [hR.reverse.eq, Units.mul_inv_cancel_right]
    · intro u v u' v' huv hu hv
      rw [matrix_step, step_injective.eq_iff] at hu hv
      rw [hR.turn _ _ ((perpendicular_iff u v).mp huv), hu, hv, Units.mul_inv_cancel_right]
  · intro h g
    obtain ⟨R, ha, hc, hb⟩ := h (matrix g) (matrix_orthogonal g) (matrix_det g)
    have he {X Y : Mat} (e : (R : Mat) * X * ↑R⁻¹ = Y) : (R : Mat) * X = Y * (R : Mat) := by
      rw [← e, Units.inv_mul_cancel_right]
    exact ⟨R, he ha, he hc, fun u v huv => he (hb u v _ _
      ((perpendicular_iff u v).mpr huv) (matrix_step g u) (matrix_step g v))⟩

/-- The faithful action fixes a common spin basis. The other actions reduce
to the uniform or cyclic rule by changes of basis constant on each axis. -/
theorem classify (hlocal : ∀ g : G, ∃ R : GL₂, ActsOn A C B g R) :
    SpinForm A C B ∨ Permutation.Reduced A C B := by
  rcases Permutation.faithful_or_reduced hlocal with ⟨ρ, hρ, ha⟩ | h
  · obtain ⟨P, hP⟩ := faithful_spin hρ
    choose R hR using fun g => ProjGenLinGroup.mk_surjective (ρ g)
    exact Or.inl (spin_form_of_basis P R (fun g => ha g _ (hR g)) (fun g => hP g _ (hR g)))
  · exact Or.inr h

/-- All three cases preserve agreement with the same target and multiplier. -/
theorem classify_matches {f : ℕ → ℚ} {l : ℂ}
    (hlocal : ∀ g : G, ∃ R : GL₂, ActsOn A C B g R)
    (hm : Matches f l (rule A C B)) :
    (∃ a c b x y w : ℂ, Matches f l
      (rule (a • (1 : Mat)) (c • (1 : Mat)) (Spin.turn b x y w))) ∨
    (∃ M, Matches f l (rule A C (fun _ _ => M))) ∨
    (∃ A' C' M : Mat, A'.IsDiag ∧ C'.IsDiag ∧
      Matches f l (rule A' C' (cyclicTurns M (Permutation.D * M * Permutation.D)))) := by
  rcases classify hlocal with hs | hr
  · exact Or.inl (hs.matches hm)
  · exact Or.inr (hr.matches hm)

/-- The classification gives a change of basis on the whole transition rule. -/
theorem CommonAction.normal {T : Walk.Blocks ℂ} (h : CommonAction T) :
    ∃ Q : Ray → GL₂, NormalRule (Walk.gauge Q T) := by
  obtain ⟨A, C, B, rfl, h⟩ := h
  rcases classify h with hs | hr
  · obtain ⟨P, a, c, b, x, y, w, he⟩ := hs.rule_eq
    exact ⟨fun _ => P, .inl ⟨a, c, b, x, y, w, he⟩⟩
  rcases hr with ⟨_, _, M, hM⟩ | ⟨_, _, A', C', M, ha, hc, hM⟩
  · refine ⟨hM.units, .inr (.inl ⟨A, C, M, ?_⟩)⟩
    rw [hM.rule_eq, Walk.cyclicTurns_same]
  · exact ⟨hM.units, .inr (.inr ⟨A', C', M, ha, hc, hM.rule_eq⟩)⟩

private theorem gauge_comp (P Q : Ray → GL₂) (T : Walk.Blocks ℂ) :
    Walk.gauge (P * Q) T = Walk.gauge Q (Walk.gauge P T) := by
  funext u v
  simp only [Walk.gauge, Pi.mul_apply, mul_inv_rev, Units.val_mul, mul_assoc]

/-- Up to independent changes of basis on the six rays the three families
are exactly the rules with a common action of proper cubic rotations. -/
theorem gauge_iff (T : Walk.Blocks ℂ) :
    (∃ P : Ray → GL₂, CommonAction (Walk.gauge P T)) ↔
    (∃ Q : Ray → GL₂, NormalRule (Walk.gauge Q T)) := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨Q, hQ⟩ := hP.normal
    exact ⟨P * Q, by rw [gauge_comp]; exact hQ⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨Q, hQ.common⟩

theorem matches_iff (f : ℕ → ℚ) (l : ℂ) :
    (∃ T, CommonAction T ∧ Matches f l T) ↔
    (∃ T, NormalRule T ∧ Matches f l T) := by
  constructor
  · rintro ⟨T, h, hm⟩
    obtain ⟨Q, hQ⟩ := h.normal
    exact ⟨_, hQ, (Walk.matches_gauge_iff Q f l T).mpr hm⟩
  · rintro ⟨T, h, hm⟩
    exact ⟨T, h.common, hm⟩

end Turns.Cube
