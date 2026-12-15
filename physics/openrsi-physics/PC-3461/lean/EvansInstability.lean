import EvansMatch
import EvansGaugeBoxes

/- Main matching result. The four interval hypotheses represented by two
EndBox values concern the ten propagated columns, never the determinant.
The two sides are free to have completely independent integration errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Matrix Set
noncomputable section
namespace PC3461.Evans
open Junction

/-- The input that must come from solving the radial ODEs. The two
families are their actual normalised jets at y = 1. -/
structure RadialBounds (X Y : ℝ → Plane) : Prop where
  inner : ContinuousOn X (Icc lo hi)
  outer : ContinuousOn Y (Icc lo hi)
  lower : EndBox boxLo (X lo) (Y lo)
  upper : EndBox boxHi (X hi) (Y hi)

theorem jets_cross {X Y : ℝ → Plane} (h : RadialBounds X Y) :
    ∃ σ ∈ Ioo lo hi, ∃ v : Ix → ℝ, v ≠ 0 ∧ matching σ (X σ) (Y σ) *ᵥ v = 0 :=
  crossing (matching_continuous h.inner h.outer)
    (complete_box h.lower gauge_lower) (complete_box h.upper gauge_upper)

/-- Conditions on a five-column basis after propagation to the junction. -/
def Admissible (σ : ℝ) (Z : Plane) : Prop :=
  fullConstraints (w σ) * Z = 0 ∧ Physical (w σ) Z

/-- A physical common jet in the growth bracket. The constraints on both
bases and their independence modulo gauge are explicit hypotheses. -/
theorem physical_crossing {X Y : ℝ → Plane} (h : RadialBounds X Y)
    (hx : ∀ σ ∈ Ioo lo hi, Admissible σ (X σ))
    (hy : ∀ σ ∈ Ioo lo hi, Admissible σ (Y σ)) :
    ∃ σ ∈ Ioo lo hi, 0 < σ ∧ Matched (w σ) (X σ) (Y σ) := by
  obtain ⟨σ,hσ,v,hv,hz⟩ := jets_cross h
  obtain ⟨cx,px⟩ := hx σ hσ
  obtain ⟨cy,py⟩ := hy σ hσ
  exact ⟨σ,hσ,bracket.1.trans hσ.1,matched_of_kernel cx cy px py hv hz⟩

theorem time_scale {σ : ℝ} (hs : σ ∈ Ioo lo hi) :
    354584 / 1000 < 1 / σ ∧ 1 / σ < 354585 / 1000 ∧
    Real.exp (σ * (1/σ)) = Real.exp 1 := by
  have hp := bracket.1.trans hs.1
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp, mul_one_div_cancel hp.ne']
  unfold lo hi at hs
  exact ⟨by linarith [hs.2], by linarith [hs.1], rfl⟩

#print axioms jets_cross
#print axioms physical_crossing
#print axioms time_scale
end PC3461.Evans
