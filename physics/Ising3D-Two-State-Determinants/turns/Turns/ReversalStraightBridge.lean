import Turns.ReversalStraight
import Turns.ReversalStraightExtraction
import Turns.ReversalMixedChart

/-!
# Normalizing the straight case of the repeated-root chart

The mixed and straight charts share their six normalized coordinates.
Here ℓ′ = ℓ + 2q and the unit is M. The only additional input is the
coefficient expansion of the normalized chart.
-/

noncomputable section
namespace Turns.Reversal.Straight

open Poles ReversalMixed

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {Q : ℚ} (x : RepeatScaled Q K)

def chart (μ : integers K) : Point K :=
  let ι := (integers K).subtype
  ![ι (μ*ReversalMixed.p x), ι (μ^2*x.E),
    ι (μ*(ReversalMixed.l x + 2*ReversalMixed.q x)), ι (μ*x.B), ι (μ*ReversalMixed.q x), ι (x.ρ*x.M)]

structure ChartData (v : Point K) (w y : K) where
  P : Exp → ℕ → K
  A : Exp → ℕ → K
  first : Expansion v A (w/2) y
  faces : First.Pattern A
  boundary : Lift v y (integers K) (ClosedResidue K)
  second : Expansion (First.nextScale v) P w (y / v 5)
  marked : MarkedExpansion (First.nextScale v) P

def ChartInput : Prop :=
  ∀ μ : integers K, μ*x.M = 1 →
    Nonempty (ChartData (chart x μ) ((Q : K)/2) ((μ : K)*x.y))

theorem chart_small (μ : integers K) (hB : residue x.B = 0) :
    Small (chart x μ) := by
  intro i
  fin_cases i
  · exact (valnorm_lt (μ*ReversalMixed.p x)).mp (by simp [ReversalMixed.p,x.d_eq])
  · exact (valnorm_lt (μ^2*x.E)).mp (by simp [x.e_eq])
  · exact (valnorm_lt (μ*(ReversalMixed.l x + 2*ReversalMixed.q x))).mp
      (by simp [ReversalMixed.l,ReversalMixed.q,x.i_eq,x.g_eq,x.rho_small])
  · exact (valnorm_lt (μ*x.B)).mp (by simp [hB])
  · exact (valnorm_lt (μ*ReversalMixed.q x)).mp (by simp [ReversalMixed.q,x.g_eq,x.rho_small])
  · exact (valnorm_lt (x.ρ*x.M)).mp (by simp [x.rho_small])

theorem chart_exclusion (h₃ : ‖(3:K)‖ < 1) (hB : residue x.B = 0)
    (hne : x.D-x.M ≠ 0 ∨ x.E ≠ 0 ∨ x.G-x.ρ*x.M*x.B ≠ 0) (h : ChartInput x) :
    False := by
  let := residue_char h₃
  have hm := x.unit.resolve_right (not_not.mpr hB)
  obtain ⟨μ,hμ⟩ := (unit_lift _ hm).exists_left_inv
  have hμ' : μ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hμ
    exact zero_ne_one hμ
  obtain ⟨d⟩ := h μ hμ
  have hr : chart x μ 5 ≠ 0 := by
    have hu : (x.M : K) ≠ 0 := norm_pos_iff.mp (by rw [norm_unit _ hm]; exact zero_lt_one)
    exact mul_ne_zero x.rho_ne hu
  have hy : ‖(μ : K)*x.y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) μ.property).trans_lt x.y_small
  have hn : ¬(chart x μ 0 = 0 ∧ chart x μ 1 = 0 ∧ chart x μ 4 = 0) := by
    rintro ⟨hp,he,hq⟩
    have hz {u : integers K} (hu : (integers K).subtype u = 0) : u = 0 :=
      (integers K).subtype_injective (hu.trans (map_zero _).symm)
    rcases hne with h₀|h₁|h₄
    · exact mul_ne_zero hμ' h₀ (hz hp)
    · exact mul_ne_zero (pow_ne_zero 2 hμ') h₁ (hz he)
    · exact mul_ne_zero hμ' h₄ (hz hq)
  exact no_straight_of_coefficients h₃ (chart_small x μ hB) hr hy hn
    d.first d.faces d.boundary d.second d.marked.slices

end Turns.Reversal.Straight
