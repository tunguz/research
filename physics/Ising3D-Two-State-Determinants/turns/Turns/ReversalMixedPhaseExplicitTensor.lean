import Turns.ReversalMixedPhaseExplicitTensorPush

/-!
# First logarithmic coefficient before specializing the explicit markers

The determinant on the first saturated face factors as a passive unit
times the affine polynomial den + num * u. Its logarithmic derivative in
u at zero has the same quotient even over a coefficient ring with zero
divisors.
-/

noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open PowerSeries Turns.Reversal.ProjectionMoments Input Turns.RepeatDegree
open Turns.Projection.Jet Face

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 900000 in
theorem tensor_marked_value (B P Q r a y u : R) :
    scaledMarked 1 B P 1 Q r a 0 y ![0,1,1] ![u,0,0] =
      passive B r a y * (den B r a y + num B P Q r a y * u) := by
  simp [scaledMarked,upper,full,low,passive,den,num]
  ring

theorem map_scaled {S : Type*} [CommRing S] (f : R →+* S) (M B P E Q r a l y : R)
    (v u : Fin 3 → R) :
    f (scaledMarked M B P E Q r a l y v u) =
      scaledMarked (f M) (f B) (f P) (f E) (f Q) (f r) (f a) (f l) (f y)
        (fun i => f (v i)) (fun i => f (u i)) := by
  simp only [scaledMarked,upper,full,low,map_mul,map_add,map_sub,map_pow,map_ofNat,map_one]

theorem marked_form (B P Q r a : R) :
    transpose R (one.push (RingHom.id R) (data B P Q r a).quotient) =
      C (passive (C B) (C r) (C a) X) *
        (C (den (C B) (C r) (C a) X) + C (num (C B) (C P) (C Q) (C r) (C a) X)*X) := by
  rw [pushQuotient]
  have hp (i : Fin 3) : C (C (one.point R i)) = one.point R⟦X⟧⟦X⟧ i := by
    fin_cases i <;> simp [point]
  have hs (i : Fin 3) : C (C (one.slope R i)) = one.slope R⟦X⟧⟦X⟧ i := by
    fin_cases i <;> simp [Face.slope]
  rw [map_scaled]
  simp only [data,RingHom.id_apply,map_mul,map_zero,map_one,transpose_CC,
    transpose_CX,transpose_X]
  simp only [hp,hs]
  have hv : one.point R⟦X⟧⟦X⟧ = ![0,1,1] := rfl
  have hu : (fun i => one.slope R⟦X⟧⟦X⟧ i * X) = ![X,0,0] := by
    funext i; fin_cases i <;> simp [Face.slope]
  rw [hv,hu,tensor_marked_value]
  simp only [passive,den,num,map_mul,map_add,map_pow,map_sub,map_one,map_ofNat]

theorem active_log [Algebra ℚ R] (B P Q r a : R) :
    coeff 1 (one.faceLog (RingHom.id R) (data B P Q r a)) *
        den (C B) (C r) (C a) X =
      num (C B) (C P) (C Q) (C r) (C a) X := by
  let D := data B P Q r a
  have h := (rows (transpose_derivative
    (one.push (RingHom.id R) D.quotient)
    (one.push_constant (RingHom.id R) D.quotient_constant))).1
  rw [← one.push_log (RingHom.id R) D.quotient_good D.quotient_constant,
    ← faceLog, show D = data B P Q r a from rfl,marked_form] at h
  simp only [map_mul,map_add,constantCoeff_C,constantCoeff_X,mul_zero,add_zero,coeff_C_mul,
    coeff_succ_mul_X,coeff_C,ite_false,Nat.one_ne_zero,zero_add] at h
  have hunit : IsUnit (passive (C B) (C r) (C a) X) := by
    rw [isUnit_iff_constantCoeff]
    simp [passive]
  apply hunit.mul_left_cancel
  rwa [mul_left_comm]

end Turns.ReversalMixed.Phase.Explicit
