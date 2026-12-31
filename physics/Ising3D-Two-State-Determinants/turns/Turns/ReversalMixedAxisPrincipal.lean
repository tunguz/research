import Turns.ReversalMixedAxisNormalize
import Mathlib.RingTheory.LaurentSeries

/-!
# The two principal coefficients on the regular slice

Here τ is an actual Laurent series variable. We factor E before looking
at Laurent coefficients, so the conclusion also holds after division by E.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Finset
variable {R : Type*} [CommRing R]

def extend (R : Type*) [CommRing R] : R⟦X⟧ →+* LaurentSeries R :=
  HahnSeries.ofPowerSeries ℤ R

theorem tau_unit : IsUnit (extend R X) := by
  refine isUnit_iff_exists_inv.mpr ⟨HahnSeries.single (-1) 1,?_⟩
  rw [extend,HahnSeries.ofPowerSeries_X,HahnSeries.single_mul_single,
    add_neg_cancel,one_mul]
  rfl

theorem no_pole (w : R⟦X⟧) (j : ℤ) (hj : j < 0) : (extend R w).coeff j = 0 := by
  exact (PowerSeries.coeff_coe w j).trans (ite_eq_left hj)

variable [Algebra ℚ R]

theorem divide_log {E : R⟦X⟧} (hE : constantCoeff E = 0) (G : R⟦X⟧) :
    E ∣ -logOf (1-E*G) := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr (constantCoeff_log (A := R))
  have hs : HasSubst (1-E*G-1) :=
    .of_constantCoeff_zero' (by simp [hE])
  rw [logOf_eq, hu, subst_mul hs, subst_X hs, sub_right_comm, sub_self,
    zero_sub, neg_mul, neg_neg]
  exact dvd_mul_of_dvd_left (dvd_mul_right E G) _

/-- At ρ=0 both requested coefficients vanish, and so does every higher
principal coefficient. The identity for all N ≥ n realizes the full
projected logarithm coefficient by a finite sum at each order n. -/
theorem regular_slice {E l : S R} (hE : constantCoeff E = 0) (hl : constantCoeff l = 0)
    (B Q : S R) :
    ∃ (z : R⟦X⟧ × S R) (d : (LaurentSeries R)⟦X⟧) (L : S R),
      solution E B l Q z ∧
      PowerSeries.map (extend R) (base E B l Q z) * d =
        -PowerSeries.map (extend R) (axisD Y E B l (lift z.1) Q) ∧
      (∀ n N : ℕ, n ≤ N →
        ∑ m ∈ range (N+1), coeff n
          (project (coeff m (logOf (marked d (PowerSeries.map (extend R) (E*z.2)))))) =
            extend R (coeff n (E*L))) ∧
      (∀ (n : ℕ) (j : ℤ), j < 0 → (extend R (coeff n L)).coeff j = 0) := by
  obtain ⟨z,d,hz,hd,h⟩ := axis_regular (extend R) tau_unit hE hl B Q
  obtain ⟨L,hL⟩ := divide_log hE z.2
  rw [hL] at h
  exact ⟨z,d,L,hz,hd,h,fun _ => no_pole _⟩

end Turns.ReversalMixed.Axis
