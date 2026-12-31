import Turns.ReversalProjectionRowRing

/-! # Integral logarithm rows after multiplication by their deformation degree

Apply the Euler operator to the amplitude η before specializing the series.
On the logarithm it clears denominators. The three moment channels have
integer weights, and the Laurent shift uses a marker independent of η,
so this derivative still preserves the coefficient subring after projection.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open PowerSeries Input.Formula Explicit RepeatDegree

variable {R : Type*} [CommRing R] {S : Subring R} (D : Diff S)

theorem Diff.channel_mem {a : A R} {j : ℕ}
    (h : ∀ k, D.d (coeff j (coeff k a)) ∈ S) (m : ℕ) (i : Fin 3) (e : ℤ) (r : ℕ) :
    D.d (coeff j (coeff r (a * channel R⟦X⟧ m i e))) ∈ S := by
  rw [channel_mul, map_sum]
  refine S.sum_mem fun p _ => ?_
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul]
  exact S.zsmul_mem (h _) _

theorem Diff.test_mem {f : Phases (A R)} {j : ℕ}
    (h : ∀ k e, D.d (coeff j (coeff k (f.coeff e))) ∈ S) (m r : ℕ) :
    D.d (coeff j (test R⟦X⟧ m r f)) ∈ S := by
  let w := channel R⟦X⟧ m
  change D.d (coeff j (coeff r (project f (w 0) (w 1) (w 2)))) ∈ S
  rw [project,Finsupp.sum,map_sum,map_sum,map_sum]
  refine S.sum_mem fun e _ => ?_
  have h₀ := D.channel_mem (a := f.coeff e) (fun k => h k e) m 0 e.1
  exact D.channel_mem (D.channel_mem h₀ m 1 e.2.1) m 2 e.2.2 r

variable [Algebra ℚ R] {M B ρ ℓ p E q : R}
  (hM : M ∈ S) (hB : B ∈ S) (hρ : ρ ∈ S) (hℓ : ℓ ∈ S)
  (hp : p ∈ S) (hE : E ∈ S) (hq : q ∈ S)

include hM hB hρ hℓ hp hE hq

theorem Diff.piece_mem (m r n j a : ℕ) :
    D.d (coeff a (piece M B ρ ℓ p E q m r n j)) ∈ S := by
  rw [piece,coeff_transpose,projected,output,coeff_mk,coeff_transpose]
  have h := D.ps.ps.ph.ps.log_mem (graded_constant _) (graded_integral S hM hB hρ hℓ hp hE hq) a
  apply D.test_mem
  intro k e
  have H := mem_psRing.mp (mem_psRing.mp (mem_phRing.mp (mem_psRing.mp h n) e) k) j
  rw [Diff.coeff_ps,Diff.coeff_ph,Diff.coeff_ps,Diff.coeff_ps] at H
  exact H

theorem Diff.nonnegative_mem (hdρ : D.d ρ = 0) (N m a : ℕ) :
    D.d (coeff a (nonnegative M B ρ ℓ p E q N m)) ∈ S := by
  have hz (k : ℕ) : D.d (ρ^k) = 0 := by
    cases k with
    | zero =>
      have h := D.rule 1 1
      rw [one_mul,mul_one,one_mul] at h
      rw [pow_zero]
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | succ i => rw [Diff.pow,hdρ,zero_mul,mul_zero]
  rw [coeff_nonnegative,map_sum]
  refine S.sum_mem fun i _ => ?_
  rw [D.rule,hz,zero_mul,zero_add]
  exact S.mul_mem (S.pow_mem hρ _)
    (D.piece_mem hM hB hρ hℓ hp hE hq _ _ _ _ _)

end Turns.Reversal.ProjectionMoments.Pole

namespace Turns.Projection.Mixed
open PowerSeries Turns.Reversal.ProjectionMoments Pole Pole.Explicit

variable {R : Type*} [CommRing R]

private theorem const_mem {S : Subring R} {a : R} (ha : a ∈ S) : C a ∈ psRing S := by
  apply mem_psRing.mpr
  intro n
  rw [coeff_C]
  split
  · exact ha
  · exact S.zero_mem

private theorem marker_mem (S : Subring R) : X ∈ psRing S := by
  apply mem_psRing.mpr
  intro n
  rw [coeff_X]
  split
  · exact S.one_mem
  · exact S.zero_mem

variable [Algebra ℚ R] (M B P E Q : R)

/-- Multiplication by the deformation degree suffices in every sector.
No bound on the other indices is needed. -/
theorem row_scaled_mem (S : Subring R) (hM : M ∈ S) (hB : B ∈ S) (hp : P ∈ S)
    (he : E ∈ S) (hq : Q ∈ S) (m d j k : ℕ) :
    (d : R⟦X⟧) * row M B P E Q m (d,j,k) ∈ psRing S := by
  let T := psRing (psRing (psRing S))
  let D := Diff.eu (psRing (psRing S))
  apply mem_psRing.mpr
  intro a
  simp only [coeff_natCast_mul,row,slice_coeff,packed]
  have H := D.nonnegative_mem (const_mem (const_mem (const_mem hM)))
    (const_mem (const_mem (const_mem hB))) (const_mem (const_mem (marker_mem S)))
    (const_mem (marker_mem (psRing S)))
    (T.mul_mem (marker_mem _) (const_mem (const_mem (const_mem hp))))
    (T.mul_mem (marker_mem _) (const_mem (const_mem (const_mem he))))
    (T.mul_mem (marker_mem _) (const_mem (const_mem (const_mem hq))))
    (by change X * derivative (C (C (X : R⟦X⟧))) = _; rw [derivative_C,mul_zero]) (d+j+k) m a
  have h := mem_psRing.mp (mem_psRing.mp (mem_psRing.mp H d) j) k
  rw [show D = Diff.eu (psRing (psRing S)) from rfl,Diff.coeff_eu,coeff_natCast_mul,
    coeff_natCast_mul] at h
  exact h

theorem row_two_mem (S : Subring R) (hM : M ∈ S) (hB : B ∈ S) (hp : P ∈ S)
    (he : E ∈ S) (hq : Q ∈ S) (j k : ℕ) :
    2 * row M B P E Q 2 (2,j,k) ∈ psRing S := by
  simpa only [Nat.cast_ofNat] using row_scaled_mem M B P E Q S hM hB hp he hq 2 2 j k

theorem row_two_lift {T : Type*} [CommRing T] (φ : T →+* R) (u v w t s : T) (j k : ℕ) :
    ∃ f : T⟦X⟧, PowerSeries.map φ f =
      2 * row (φ u) (φ v) (φ w) (φ t) (φ s) 2 (2,j,k) := by
  have H := row_two_mem (φ u) (φ v) (φ w) (φ t) (φ s) φ.range
    ⟨u,rfl⟩ ⟨v,rfl⟩ ⟨w,rfl⟩ ⟨t,rfl⟩ ⟨s,rfl⟩ j k
  have h := mem_psRing.mp H
  simp only [RingHom.mem_range] at h
  choose f hf using h
  refine ⟨PowerSeries.mk f, ?_⟩
  ext1 n
  rw [coeff_map,coeff_mk,hf]

end Turns.Projection.Mixed
