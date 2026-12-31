import Magnetization.SpinFlip

/-!
# Conditioning the ghost spin

The ghost is a single extra spin with coupling `h` to every real site.
Conditioning its Gibbs law gives the two opposite fields. In two independent
samples, the factor `1 - σ_g σ'_g` selects precisely the two opposite-sign cases.
-/

namespace Magnetization.SpinGraph
open Ising3D Finset
noncomputable section

variable {V : Type} [DecidableEq V]

/-- `true` is the positive sign of the ghost. -/
def ghostSpin (g : Bool) : ℝ := if g then 1 else -1

/-- The Gibbs mass of an augmented spin state in `univ ×ˢ A.powerset`. -/
def ghostGibbs (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (x : Bool × Finset V) : ℝ :=
  Real.exp (K * (∑ e ∈ edges E A, pair x.2 e) +
    h * ∑ i ∈ A, ghostSpin x.1 * spin x.2 i) / (2 * part E K h A)

variable (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V)

theorem ghostGibbs_pos (x : Bool × Finset V) : 0 < ghostGibbs E K h A x :=
  div_pos (Real.exp_pos _) (mul_pos (by norm_num) (part_pos E K h A))

theorem ghostGibbs_eq (g : Bool) (s : Finset V) :
    ghostGibbs E K h A (g, s) = boltz E K (h * ghostSpin g) A s / (2 * part E K h A) := by
  simp only [ghostGibbs, boltz, ← mul_sum, mul_assoc]

private theorem part_ghostSpin (g : Bool) :
    part E K (h * ghostSpin g) A = part E K h A := by
  cases g <;> simp [ghostSpin, part_neg]

/-- Spin reversal gives equal mass to both signs of the ghost. -/
theorem ghostSign_mass (g : Bool) :
    ∑ s ∈ A.powerset, ghostGibbs E K h A (g, s) = 1 / 2 := by
  simp only [ghostGibbs_eq, ← sum_div]
  change part E K (h * ghostSpin g) A / (2 * part E K h A) = _
  rw [part_ghostSpin]
  have hZ := part_pos E K h A
  field_simp

theorem ghostGibbs_sum :
    ∑ x ∈ (univ ×ˢ A.powerset), ghostGibbs E K h A x = 1 := by
  rw [sum_product]
  simp only [ghostSign_mass, Fintype.sum_bool]
  norm_num

/-- Joint mass of a specified ghost sign and a configuration on the marked sites. -/
def ghostJoint (g : Bool) : ℝ :=
  ∑ s ∈ A.powerset, if s ∩ T = u then ghostGibbs E K h A (g, s) else 0

theorem ghostJoint_eq (g : Bool) :
    ghostJoint E K h A T u g = law E K (h * ghostSpin g) A T u / 2 := by
  simp only [ghostJoint, ghostGibbs_eq, law, part_ghostSpin, marg, sum_div]
  refine sum_congr rfl fun s _ => ?_
  split <;> ring

/-- Conditional mass given the sign of the extra spin. -/
def ghostConditional (g : Bool) : ℝ :=
  ghostJoint E K h A T u g / (∑ s ∈ A.powerset, ghostGibbs E K h A (g, s))

theorem ghostConditional_eq (g : Bool) :
    ghostConditional E K h A T u g = law E K (if g then h else -h) A T u := by
  rw [ghostConditional, ghostSign_mass, ghostJoint_eq]
  cases g <;> simp [ghostSpin]

/-- For a prescribed spin pattern on `T`, the sum of the two spins at each
site is twice the prescribed value exactly when both restrictions agree with it. -/
theorem ghost_pair_pin_iff (hu : u ⊆ T) (s t : Finset V) :
    (s ∩ T = u ∧ t ∩ T = u) ↔ (∀ i ∈ T, spin s i + spin t i = 2 * spin u i) := by
  have key (i : V) :
      (spin s i + spin t i = 2 * spin u i) ↔ ((i ∈ s ↔ i ∈ u) ∧ (i ∈ t ↔ i ∈ u)) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> by_cases h : i ∈ u <;>
      norm_num [spin, hs, ht, h]
  simp_rw [key]
  constructor
  · rintro ⟨hs, ht⟩ i hi
    exact ⟨by rw [← hs, mem_inter, and_iff_left hi], by rw [← ht, mem_inter, and_iff_left hi]⟩
  · intro hf
    constructor
    · ext i
      exact mem_inter.trans ⟨fun ha => (hf i ha.2).1.mp ha.1,
        fun hi => ⟨(hf i (hu hi)).1.mpr hi, hu hi⟩⟩
    · ext i
      exact mem_inter.trans ⟨fun ha => (hf i ha.2).2.mp ha.1,
        fun hi => ⟨(hf i (hu hi)).2.mpr hi, hu hi⟩⟩

/-- Expectation of the ghost insertion with both independent samples pinned on `T`. -/
def ghostPairInsertion : ℝ :=
  ∑ g : Bool, ∑ g' : Bool, ∑ s ∈ A.powerset, ∑ t ∈ A.powerset,
    if s ∩ T = u ∧ t ∩ T = u then
      (1 - ghostSpin g * ghostSpin g') * ghostGibbs E K h A (g, s) * ghostGibbs E K h A (g', t)
    else 0

theorem ghostPairInsertion_eq :
    ghostPairInsertion E K h A T u = law E K h A T u * law E K (-h) A T u := by
  calc
    _ = ∑ g : Bool, ∑ g' : Bool, (1 - ghostSpin g * ghostSpin g') *
          ghostJoint E K h A T u g * ghostJoint E K h A T u g' := by
      unfold ghostPairInsertion ghostJoint
      refine sum_congr rfl fun g _ => sum_congr rfl fun g' _ => ?_
      rw [mul_sum (a := 1 - ghostSpin g * ghostSpin g'), sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      by_cases hs : s ∩ T = u <;> by_cases ht : t ∩ T = u <;> simp [hs, ht]
    _ = _ := by
      simp [ghostJoint_eq, ghostSpin]
      ring

theorem ghostPairInsertion_conditional :
    ghostPairInsertion E K h A T u =
      ghostConditional E K h A T u true * ghostConditional E K h A T u false := by
  simp [ghostPairInsertion_eq, ghostConditional_eq]

end
end Magnetization.SpinGraph
