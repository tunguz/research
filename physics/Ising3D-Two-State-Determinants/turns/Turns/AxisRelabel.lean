import Turns.AxisWalk
import Turns.CubeSites

/-!
# All eight sign assignments on the negative rays

Relabeling the axes cyclically preserves the orientation of both ordered
triples of turn blocks. The corresponding permutation of the displacement
coordinates preserves the constant term at every order.
-/

noncomputable section

namespace Turns.Axis

open Walk

/-- Arbitrary signed axis turns, ordered 12, 23, 31, 21, 32, 13. Only a
negative outgoing row gets its axis multiplier. -/
def signedTurns (η : Fin 3 → ℂ) (A B D E F G : Pair ℂ) : Blocks ℂ :=
  fun u v => (if u.2 then (1 : ℂ) else η u.1) • axes A B D E F G u.1 v.1

/-- Rotate the labels so the former axis 1 becomes the new axis 0. -/
def shiftSigns (η : Fin 3 → ℂ) (i : Fin 3) : ℂ := η (i + 1)

private def cyclic : Cube.G := Cube.liftAxes (Equiv.addRight 1)

private theorem cyclic_apply : ∀ u : Ray, Cube.rayPerm cyclic u = (u.1 + 1, u.2) := by
  decide +kernel

private theorem cyclic_axes (A B D E F G : Pair ℂ) (i j : Fin 3) :
    axes A B D E F G (i + 1) (j + 1) = axes B D A F G E i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem cyclic_rule (η : Fin 3 → ℂ) (A B D E F G S C : Pair ℂ) (u v : Ray) :
    rule S C (signedTurns (shiftSigns η) B D A F G E) u v =
    rule S C (signedTurns η A B D E F G) (Cube.rayPerm cyclic u) (Cube.rayPerm cyclic v) := by
  have he : rev (Cube.rayPerm cyclic u) = Cube.rayPerm cyclic (rev u) := by
    rw [cyclic_apply, cyclic_apply]
    rfl
  simp only [rule, he, (Cube.rayPerm cyclic).injective.eq_iff]
  simp only [signedTurns, cyclic_apply, shiftSigns, cyclic_axes]

/-- The two cyclic triples of matrices rotate in parallel. -/
theorem moment_shift (η : Fin 3 → ℂ) (A B D E F G S C : Pair ℂ) (n : ℕ) :
    moment (rule S C (signedTurns η A B D E F G)) n =
      moment (rule S C (signedTurns (shiftSigns η) B D A F G E)) n := by
  symm
  apply moment_eq_of_trace_equiv (Cube.rayPerm cyclic) _ (Cube.step_rayPerm cyclic)
  intro u zs
  apply congrArg Matrix.trace
  suffices ∀ r s, Spin.chain (rule S C (signedTurns (shiftSigns η) B D A F G E)) r s zs =
      Spin.chain (rule S C (signedTurns η A B D E F G)) (Cube.rayPerm cyclic r)
        (Cube.rayPerm cyclic s) (zs.map (Cube.rayPerm cyclic)) from this u u
  induction zs with
  | nil => exact cyclic_rule η A B D E F G S C
  | cons w zs ih =>
    intro r s
    rw [Spin.chain, List.map_cons, Spin.chain, cyclic_rule, ih]

/-- Each sign pattern is either constant, or has a unique distinguished
axis which a cyclic relabeling places first. -/
theorem canonical_signs (η : Fin 3 → ℂ) (hη : ∀ i, η i = 1 ∨ η i = -1) :
    ∃ (b : Pattern) (s : ℚ), (s = 1 ∨ s = -1) ∧
      (η = negativeSigns b s ∨ shiftSigns η = negativeSigns b s ∨
       shiftSigns (shiftSigns η) = negativeSigns b s) := by
  rcases hη 0 with h0 | h0 <;> rcases hη 1 with h1 | h1 <;> rcases hη 2 with h2 | h2
  case' inl.inl.inl => refine ⟨.uniform, 1, .inl rfl, .inl ?_⟩
  case' inl.inl.inr => refine ⟨.mixed, -1, .inr rfl, .inr (.inr ?_)⟩
  case' inl.inr.inl => refine ⟨.mixed, -1, .inr rfl, .inr (.inl ?_)⟩
  case' inl.inr.inr => refine ⟨.mixed, 1, .inl rfl, .inl ?_⟩
  case' inr.inl.inl => refine ⟨.mixed, -1, .inr rfl, .inl ?_⟩
  case' inr.inl.inr => refine ⟨.mixed, 1, .inl rfl, .inr (.inl ?_)⟩
  case' inr.inr.inl => refine ⟨.mixed, 1, .inl rfl, .inr (.inr ?_)⟩
  case' inr.inr.inr => refine ⟨.uniform, -1, .inr rfl, .inl ?_⟩
  all_goals
    funext i
    fin_cases i <;> norm_num [shiftSigns, negativeSigns, h0, h1, h2]

private theorem shift_through {N : ℕ} {μ : ℂ} {η : Fin 3 → ℂ}
    {A B D E F G S C : Pair ℂ} (h : Through N μ (rule S C (signedTurns η A B D E F G))) :
    Through N μ (rule S C (signedTurns (shiftSigns η) B D A F G E)) :=
  h.transfer (moment_shift η A B D E F G S C)

variable (hex : ∀ b : Pattern, ∀ s : ℚ, s = 1 ∨ s = -1 → Excluded b s 18)
  (η : Fin 3 → ℂ) (hη : ∀ i, η i = 1 ∨ η i = -1)

include hex hη

/-- Three arbitrary matrices with adjugates on the opposite pairs,
for all eight choices of signs and arbitrary scalar straight and reverse blocks. -/
theorem all_signs_adjugate (a c : ℂ) (A B D : Pair ℂ) (μ : ℂ) :
    ¬ Through 18 μ (rule (a • 1) (c • 1)
      (signedTurns η A B D A.adjugate B.adjugate D.adjugate)) := by
  intro h
  obtain ⟨b, s, hs, he⟩ := canonical_signs η hη
  have hn := (hex b s hs).walk_adjugate (by decide) a c
  rcases he with he | he | he
  · rw [he] at h
    exact hn A B D μ h
  · have h' := shift_through h
    rw [he] at h'
    exact hn B D A μ h'
  · have h' := shift_through (shift_through h)
    rw [he] at h'
    exact hn D A B μ h'

/-- Six independent scalar turn parameters with all eight choices of signs. -/
theorem all_signs_scalar (a c u v w x y z μ : ℂ) :
    ¬ Through 18 μ (rule (a • 1) (c • 1)
      (signedTurns η (u • 1) (v • 1) (w • 1) (x • 1) (y • 1) (z • 1))) := by
  intro h
  obtain ⟨b, s, hs, he⟩ := canonical_signs η hη
  have hn := (hex b s hs).walk_scalar (by decide) a c
  rcases he with he | he | he
  · rw [he] at h
    exact hn u v w x y z μ h
  · have h' := shift_through h
    rw [he] at h'
    exact hn v w u y z x μ h'
  · have h' := shift_through (shift_through h)
    rw [he] at h'
    exact hn w u v z x y μ h'

end Turns.Axis
