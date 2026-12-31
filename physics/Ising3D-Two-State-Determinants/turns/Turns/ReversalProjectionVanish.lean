import Turns.ReversalProjectionDivide

/-!
# Evaluated equations in the separated groups

The scalar cancellations of the first and second groups take place in
characteristic zero. For the common group first split the divided derivative
integrally and only then evaluate it. The field need not be complete if
the matching sums are given.
-/
noncomputable section
namespace Turns.Projection
open scoped PowerSeries Polynomial
open Filter Topology Turns.Decay Turns.Decay.PoleGroup

variable {R k K ι : Type*} [CommRing R] [Nontrivial R] [Field k] [CharP k 3]
    [NormedField K] [IsUltrametricDist K] [CharZero K]
    (ρ : R →+* k) (hρ : ∀ a, ρ a ≠ 0 → IsUnit a)
    (φ : R →+* K) (hφ : ∀ x, ‖φ x‖ ≤ 1)
    {M B : R} {z j₀ j₁ j₂ j₃ : ι → R⟦X⟧} {L : ℕ → K}
    (h : ∀ i, Sector M B (j₀ i) (j₁ i) (j₂ i) (j₃ i)) (hb : ρ B ≠ 0)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (PowerSeries.coeff n (z i))‖ < ε)
    (hs : ∀ n, HasSum (fun i => φ (PowerSeries.coeff n (z i))) (L n))
    (hd : Tendsto L atTop (𝓝 0))

include hφ h hb hu hs hd

omit [CharZero K] in
theorem common_group (ha : ρ M - ρ B ≠ 0)
    (hz : ∀ i, z i ∈ (ofResidue ρ hρ ha).split.ambient)
    (hdiv : ∀ i, -6*z i = total (j₀ i) (j₁ i) (j₂ i) (j₃ i)) :
    let P := (ofResidue ρ hρ ha).split.part
    ∃ w : ι → R⟦X⟧, (∀ i, w i ∈ (ofResidue ρ hρ ha).split.left) ∧
      (∀ i, 3*w i = -4*P (j₃ i)) ∧
      ∀ n, HasSum (fun i => φ (PowerSeries.coeff n (-2*P (j₂ i) + w i))) 0 := by
  choose w hw he he' using fun i => (h i).divided ρ hρ hb ha (hz i) (hdiv i)
  refine ⟨w,hw,he,fun n => ?_⟩
  refine ((ofResidue ρ hρ ha).ultra_part_zero φ hφ hz hu hs hd n).congr_fun fun i => ?_
  rw [he' i]

variable (hdiv : ∀ i, -6*z i = total (j₀ i) (j₁ i) (j₂ i) (j₃ i))

include hdiv

omit h hb [CharP k 3] in
private theorem vanish {c : k} (ha : c ≠ 0)
    (hz : ∀ i, z i ∈ (ofResidue ρ hρ ha).split.ambient) (d : ℕ) (hd' : d ≠ 0)
    (f : ι → R⟦X⟧)
    (he : ∀ i, (ofResidue ρ hρ ha).split.part (total (j₀ i) (j₁ i) (j₂ i) (j₃ i)) =
      d • (ofResidue ρ hρ ha).split.part (f i))
    (n : ℕ) : HasSum (fun i => φ (PowerSeries.coeff n
      ((ofResidue ρ hρ ha).split.part (f i)))) 0 := by
  let G := ofResidue ρ hρ ha
  have hs' := (G.ultra_part_zero φ hφ hz hu hs hd n).mul_left (-6 / (d:K))
  rw [mul_zero] at hs'
  refine hs'.congr_fun fun i => ?_
  have e : -6*G.split.part (z i) = d • G.split.part (f i) := by
    rw [← part_neg_six G (hz i), hdiv]
    exact he i
  have e' := congrArg (fun v => φ (PowerSeries.coeff n v)) e
  rw [show (-6 : R⟦X⟧) = PowerSeries.C (-6 : R) by rw [map_neg,map_ofNat],
      PowerSeries.coeff_C_mul,map_mul,map_neg,map_ofNat,map_nsmul,map_nsmul,nsmul_eq_mul] at e'
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd'
  dsimp only [G] at *
  field_simp
  linear_combination -e'

theorem first_group (ha : ρ M ≠ 0)
    (hz : ∀ i, z i ∈ (ofResidue ρ hρ ha).split.ambient)
    (n : ℕ) : HasSum (fun i => φ (PowerSeries.coeff n
      ((ofResidue ρ hρ ha).split.part (j₁ i)))) 0 := by
  apply vanish ρ hρ φ hφ hu hs hd hdiv ha hz 6 (by decide) j₁ _ n
  intro i
  rw [nsmul_eq_mul,Nat.cast_ofNat]
  exact (h i).isolate_first ρ hρ hb ha

theorem second_group (ha : ρ M + ρ B ≠ 0)
    (hz : ∀ i, z i ∈ (ofResidue ρ hρ ha).split.ambient)
    (n : ℕ) : HasSum (fun i => φ (PowerSeries.coeff n
      ((ofResidue ρ hρ ha).split.part (j₂ i)))) 0 := by
  apply vanish ρ hρ φ hφ hu hs hd hdiv ha hz 12 (by decide) j₂ _ n
  intro i
  rw [nsmul_eq_mul,Nat.cast_ofNat]
  exact (h i).isolate_second ρ hρ hb ha

end Turns.Projection
