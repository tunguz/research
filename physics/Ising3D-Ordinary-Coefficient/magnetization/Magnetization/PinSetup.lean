import Magnetization.Partition

/-!
# The induction parameters for the real-part inequality

An activity of norm below one corresponds to a strictly positive real field.
In a complete graph with strictly positive couplings, pinning such a vertex
puts every remaining activity in the open disk. Erasing its real field
instead preserves the graph and decreases the number of strict inequalities.
-/

open scoped ComplexConjugate

noncomputable section
namespace Magnetization

variable {V : Type*} [DecidableEq V]

def radial (z : V → ℂ) : V → ℂ := fun i ↦ (‖z i‖ : ℂ)
def pinned (J : V → V → ℝ) (v : V) (z : V → ℂ) : V → ℂ := fun i ↦ z i * (J i v : ℂ)

def HalfAt (J : V → V → ℝ) (s : Finset V) (z : V → ℂ) (o : V) : Prop :=
  configSum J s z (fun _ ↦ 1) ≠ 0 ∧
  0 ≤ (configSum J s (radial z) (spinAt o) / configSum J s (radial z) (fun _ ↦ 1)).re ∧
  (configSum J s (radial z) (spinAt o) / configSum J s (radial z) (fun _ ↦ 1)).re ≤
    (configSum J s z (spinAt o) / configSum J s z (fun _ ↦ 1)).re

def HalfOn (J : V → V → ℝ) (s : Finset V) (z : V → ℂ) : Prop := ∀ o ∈ s, HalfAt J s z o

variable {J : V → V → ℝ} {s : Finset V} {v o : V} {z : V → ℂ}

omit [DecidableEq V] in
theorem pin_radial (hJ : ∀ i j, 0 < J i j ∧ J i j < 1) (v : V) (z : V → ℂ) :
    pinned J v (radial z) = radial (pinned J v z) := by
  funext i
  simp [pinned, radial, abs_of_pos (hJ i v).1]

theorem pin_ne (hp : HalfOn J s z) : configSum J s z (fun _ ↦ 1) ≠ 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp [configSum, cutWeight]
  · exact (hp i hi).1

theorem pin_outcome (hp : HalfOn J s z) (hr : 0 < (configSum J s (radial z) (fun _ ↦ 1)).re)
    (o : V) : HalfAt J s z o := by
  by_cases h : o ∈ s
  · exact hp o h
  have hz := pin_ne hp
  have hr' : configSum J s (radial z) (fun _ ↦ 1) ≠ 0 := fun he ↦ by simp [he] at hr
  simp [HalfAt, configSum_spin_outside J h, div_self hr', hz]

theorem pin_update (J : V → V → ℝ) (hv : v ∉ s) (z : V → ℂ) (u : ℂ) (f : Finset V → ℂ) :
    configSum J (insert v s) (Function.update z v u) f =
      configSum J s (pinned J v z) f + u * minusSum J s v z f := by
  have he : ∀ i ∈ s, Function.update z v u i = z i :=
    fun i hi ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _
  rw [configSum_insert J hv, Function.update_self, minusSum_congr J v he]
  exact congrArg (· + u * minusSum J s v z f) (configSum_congr J (s := s) (fun i hi ↦ by
    simp only [pinned, he i hi]) f)

/-- The two boundary comparisons, at an arbitrary site and at the deleted site. -/
theorem pin_boundary (hv : v ∉ s) {u : ℂ} (hu : ‖u‖ = 1)
    (hh : HalfAt J (insert v s) (Function.update z v u) o) :
    let A := configSum J s (pinned J v z) (fun _ ↦ 1)
    let B := minusSum J s v z (fun _ ↦ 1)
    let C := configSum J s (pinned J v z) (spinAt o)
    let D := minusSum J s v z (spinAt o)
    let A₀ := configSum J s (pinned J v (radial z)) (fun _ ↦ 1)
    let B₀ := minusSum J s v (radial z) (fun _ ↦ 1)
    let C₀ := configSum J s (pinned J v (radial z)) (spinAt o)
    let D₀ := minusSum J s v (radial z) (spinAt o)
    A + u * B ≠ 0 ∧ 0 ≤ ((C₀ + D₀) / (A₀ + B₀)).re ∧
    ((C₀ + D₀) / (A₀ + B₀)).re ≤ ((C + u * D) / (A + u * B)).re := by
  have he : radial (Function.update z v u) = Function.update (radial z) v 1 := by
    funext i
    by_cases h : i = v <;> simp [radial, h, hu]
  simpa only [HalfAt, he, pin_update J hv, one_mul] using hh

end Magnetization
