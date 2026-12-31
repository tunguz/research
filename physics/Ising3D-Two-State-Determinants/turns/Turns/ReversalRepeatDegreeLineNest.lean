import Turns.ReversalRepeatDegreeLine
import Turns.ReversalWalkTensorMap

/-! # Specialization of the ordinary determinant series on the defect line -/
noncomputable section
namespace Turns.Repeated
open PowerSeries Axis RepeatDegree

private theorem map_line {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (v J : R) :
    φ ∘ line v J = line (φ v) (φ J) := by
  funext i
  fin_cases i <;> simp [line]

private theorem transpose_x {R : Type*} [CommRing R] :
    transpose R X = C X := by
  have h := transpose_involution (C (X : R⟦X⟧))
  rw [transpose_C, map_X] at h
  exact h

private theorem transpose_x2 {R : Type*} [CommRing R] :
    transpose R (C (X^2)) = X^2 := by
  rw [transpose_C, map_pow, map_X]

variable {K : Type*} [Field K] [CharZero K]

theorem map_line_series (φ : Walk.Laurent (K⟦X⟧) →+* Three K)
    (hs : ∀ x, PowerSeries.map φ (ReversalTensor.scalar x) = C (PowerSeries.map embed x))
    (hw : ∀ j : Fin 3, PowerSeries.map φ ((ReversalTensor.weight (R:=K⟦X⟧) true + ReversalTensor.weight (R:=K⟦X⟧) false) j)
      = transpose _ (pz j)) :
    PowerSeries.map φ (ReversalTensor.series (line (algebraMap ℚ K⟦X⟧ (1/2)) X)) =
      bondLine K := by
  have hc (q : ℚ) : C (PowerSeries.map (embed (K:=K)) (algebraMap ℚ K⟦X⟧ q)) =
      transpose _ (C (algebraMap ℚ (Three K) q)) := by
    simp only [RingHom.map_rat_algebraMap]
  have hx : C (PowerSeries.map (embed (K:=K)) X) =
      transpose _ (X : (Three K)⟦X⟧) := by
    rw [map_X]
    exact (transpose_x (R:=AxisRing K)).symm
  rw [ReversalTensor.series, bondLine, rawLine]
  erw [ReversalTensor.map_invariant (R:=(Walk.Laurent (K⟦X⟧))⟦X⟧) (S:=(Three K)⟦X⟧) (PowerSeries.map φ),
    ReversalTensor.map_invariant (R:=(Three K)⟦X⟧) (S:=(Three K)⟦X⟧) (transpose (AxisRing K))]
  congr 1
  · change (⇑((PowerSeries.map φ).comp ReversalTensor.scalar)) ∘
      line (algebraMap ℚ K⟦X⟧ (1/2)) X = _
    erw [map_line (R:=K⟦X⟧) (S:=(Three K)⟦X⟧) ((PowerSeries.map φ).comp ReversalTensor.scalar),
      map_line (R:=(Three K)⟦X⟧) (S:=(Three K)⟦X⟧) (transpose (AxisRing K))]
    simp only [RingHom.comp_apply, hs, hc, hx]
  · rw [map_pow, map_X]
    exact (transpose_x2 (R:=AxisRing K)).symm
  · exact funext hw

theorem line_log_coeff (φ : Walk.Laurent (K⟦X⟧) →+* Three K)
    (hp : ∀ p, ct3 (φ p) = p.coeff 0)
    (hs : ∀ x, PowerSeries.map φ (ReversalTensor.scalar x) = C (PowerSeries.map embed x))
    (hw : ∀ j : Fin 3, PowerSeries.map φ ((ReversalTensor.weight (R:=K⟦X⟧) true + ReversalTensor.weight (R:=K⟦X⟧) false) j)
      = transpose _ (pz j)) (n : ℕ) :
    (coeff n (logOf (ReversalTensor.series (line (algebraMap ℚ K⟦X⟧ (1/2)) X)))).coeff 0 =
      coeff n (projectSeries (logOf (bondLine K))) := by
  rw [← map_line_series φ hs hw, log_map _ _ (ReversalTensor.constant_series _),
    projectSeries, coeff_mk, coeff_map, hp]

end Turns.Repeated
