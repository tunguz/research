import EvansPolar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Differentiate the polar coordinate change. A local polar angle is
needed only off the axis. Its derivative does not depend on the choice
of a branch of that angle. -/
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section
namespace PC3461.Evans.Symbol.Polar

variable {x : ℝ → Coord} {v : Coord} {t : ℝ}
  (hd : ∀ i, HasDerivAt (fun z => x z i) (v i) t)
include hd

theorem lat_deriv {σ : ℝ} (hσ : σ^2 = 1) (hx : x t ∈ disk) :
    HasDerivAt (fun z => lat σ (x z)) (north σ (x t) v) t := by
  have hp : 0 < 1 - radius (x t) := sub_pos.mpr hx.2
  have hh : HasDerivAt (fun z => 1 - radius (x z))
      (-(2*x t 2*v 2 + 2*x t 3*v 3)) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,radius,Pi.add_apply,Pi.pow_apply] using!
      ((((hd 2).pow 2).add ((hd 3).pow 2)).const_sub 1)
  apply ((hh.sqrt hp.ne').const_mul σ).congr_deriv
  have hs := Real.sqrt_pos.mpr hp
  have h : σ ≠ 0 := fun he => by simp [he] at hσ
  rw [north,lat]
  field_simp
  linear_combination -(x t 2*v 2 + x t 3*v 3) * hσ

theorem az_deriv (hr : 0 < radius (x t)) {R φ : ℝ → ℝ}
    (hR : DifferentiableAt ℝ R t) (hφ : DifferentiableAt ℝ φ t)
    (hx : ∀ᶠ z in 𝓝 t, x z 2 = R z * Real.cos (φ z) ∧ x z 3 = R z * Real.sin (φ z)) :
    HasDerivAt φ (az (x t) v / radius (x t)) t := by
  have h₁ := (hd 2).unique ((hR.hasDerivAt.mul hφ.hasDerivAt.cos).congr_of_eventuallyEq
    (hx.mono (fun _ h => h.1)))
  have h₂ := (hd 3).unique ((hR.hasDerivAt.mul hφ.hasDerivAt.sin).congr_of_eventuallyEq
    (hx.mono (fun _ h => h.2)))
  apply hφ.hasDerivAt.congr_deriv
  rw [eq_div_iff hr.ne',radius,az,h₁,h₂,hx.self_of_nhds.1,hx.self_of_nhds.2]
  ring

theorem angular_deriv {σ : ℝ} (hσ : σ^2 = 1) (hx : x t ∈ disk)
    (hr : 0 < radius (x t)) {R φ : ℝ → ℝ}
    (hR : DifferentiableAt ℝ R t) (hφ : DifferentiableAt ℝ φ t)
    (hp : ∀ᶠ z in 𝓝 t, x z 2 = R z * Real.cos (φ z) ∧ x z 3 = R z * Real.sin (φ z)) :
    HasDerivAt (fun z => ![x z 0,x z 1-σ/2*φ z,lat σ (x z),φ z])
      (angular σ (x t) v) t := by
  have ha := az_deriv hd hr hR hφ hp
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hd 0
  · exact (hd 1).sub (ha.const_mul (σ/2))
  · exact lat_deriv hd hσ hx
  · exact ha

#print axioms angular_deriv
end PC3461.Evans.Symbol.Polar
