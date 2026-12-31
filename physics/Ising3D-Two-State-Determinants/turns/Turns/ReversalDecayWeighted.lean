import Turns.ReversalDecayPhase
import Turns.ReversalDecayGraded
import Turns.ReversalProjectionMomentsEuler

/-!
# Four independent weights on the projected logarithm

The thermal index, both auxiliary power-series indices and each signed
phase exponent clear the same logarithm coefficient separately. Only after
these integral identities are available do we form the moment functional.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries Input.Formula

variable {R : Type*} [CommRing R] [Algebra ℚ R] (S : Subring R)
    {Z : Double (A R)} (h₀ : constantCoeff Z = 1)
    (hz : Z ∈ psRing (psRing (phRing (psRing (psRing S)))))

def logSlice (Z : Double (A R)) (y n : ℕ) := coeff n (coeff y (logOf Z))

include h₀ hz

theorem weighted_y (y n k j : ℕ) (e : Exponents) :
    (y : R) * coeff j (coeff k ((logSlice Z y n).coeff e)) ∈ S := by
  have h := Decay.coeff_log_mem _ h₀ (mem_psRing.mp hz) y
  have H := mem_psRing.mp (mem_psRing.mp (mem_phRing.mp (mem_psRing.mp h n) e) k) j
  rw [coeff_natCast_mul,AddMonoidAlgebra.coeff_natCast_mul,coeff_natCast_mul,
    coeff_natCast_mul] at H
  exact H

theorem weighted_phase (w : Exponents →+ ℤ) (y n k j : ℕ) (e : Exponents) :
    (w e : R) * coeff j (coeff k ((logSlice Z y n).coeff e)) ∈ S := by
  have h := (Diff.index (psRing (psRing S)) w).ps.log_mem h₀ hz y
  have H := mem_psRing.mp (mem_psRing.mp (mem_phRing.mp (mem_psRing.mp h n) e) k) j
  rw [Diff.coeff_ps,Diff.coeff_index,coeff_intCast_mul,coeff_intCast_mul] at H
  exact H

theorem weighted_k (y n k j : ℕ) (e : Exponents) :
    (k : R) * coeff j (coeff k ((logSlice Z y n).coeff e)) ∈ S := by
  have h := (Diff.eu (psRing S)).ph.ps.log_mem h₀ hz y
  have H := mem_psRing.mp (mem_psRing.mp (mem_phRing.mp (mem_psRing.mp h n) e) k) j
  rw [Diff.coeff_ps,Diff.coeff_ph,Diff.coeff_eu,coeff_natCast_mul] at H
  exact H

theorem weighted_j (y n k j : ℕ) (e : Exponents) :
    (j : R) * coeff j (coeff k ((logSlice Z y n).coeff e)) ∈ S := by
  have h := (Diff.eu S).ps.ph.ps.log_mem h₀ hz y
  have H := mem_psRing.mp (mem_psRing.mp (mem_phRing.mp (mem_psRing.mp h n) e) k) j
  rw [Diff.coeff_ps,Diff.coeff_ph,Diff.coeff_ps,Diff.coeff_eu] at H
  exact H

/-- Positive Y-degree a, with y = a+r+j before the Laurent shift.
The r contribution includes all three independent moment factors. -/
theorem weighted_shift (m n r j a : ℕ) :
    (a:R) * coeff j (test R⟦X⟧ m r (logSlice Z (a+(r+j)) n)) ∈ S := by
  let y := a+(r+j)
  let f := logSlice Z y n
  let t := coeff j (test R⟦X⟧ m r f)
  have hy : (y:R) * t ∈ S :=
    test_smul (y:R) S m r j f (fun k e => weighted_y S h₀ hz y n k j e)
  have hj : (j:R) * t ∈ S :=
    test_smul (j:R) S m r j f (fun k e => weighted_j S h₀ hz y n k j e)
  have hr : (r:R) * t ∈ S := by
    apply test_integral S m r j f
    · exact fun k e => weighted_phase S h₀ hz ⟨⟨fun x => x.1,rfl⟩,fun _ _ => rfl⟩ y n k j e
    · exact fun k e => weighted_phase S h₀ hz ⟨⟨fun x => x.2.1,rfl⟩,fun _ _ => rfl⟩ y n k j e
    · exact fun k e => weighted_phase S h₀ hz ⟨⟨fun x => x.2.2,rfl⟩,fun _ _ => rfl⟩ y n k j e
    · exact fun k e => weighted_k S h₀ hz y n k j e
  change (a:R) * t ∈ S
  have hs := S.sub_mem hy (S.add_mem hr hj)
  rw [show y = a+(r+j) from rfl,Nat.cast_add,Nat.cast_add,add_mul,add_mul,
    add_sub_cancel_right] at hs
  exact hs

end Turns.Reversal.ProjectionMoments.Pole.Explicit
