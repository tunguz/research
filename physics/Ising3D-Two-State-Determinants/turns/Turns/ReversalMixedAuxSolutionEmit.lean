import Turns.ReversalMixedAuxSolutionPoly
import Turns.ReversalMixedCoeff

/-!
# Two consistent expansions of the axis solution

Passing from integral coefficients to characteristic zero is required only
for the formal logarithm. For every coefficient of the integrally solved
branch the dependence on the thermal variable is polynomial. Transpose
the two variables only after checking the constant terms on both axes.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis.Poly
open PowerSeries RepeatDegree Projection.Mixed
variable {R K : Type*} [CommRing R] [CommRing K]

def embed (φ : R →+* K) : A R →+* A K :=
  PowerSeries.map (Polynomial.mapRingHom φ)

def emit (K : Type*) [CommRing K] : A K →+* K⟦X⟧⟦X⟧ :=
  (transpose K).comp (PowerSeries.map Polynomial.coeToPowerSeries.ringHom)

theorem emit_coeff (G : A K) (n : ℕ) : slice n (emit K G) = (coeff n G : Polynomial K) := by
  rw [slice,emit,RingHom.comp_apply,transpose_involution,coeff_map]
  rfl

theorem emit_X (φ : R →+* K) : emit K (embed φ Y) = X := by
  rw [emit,RingHom.comp_apply,embed,Y,map_C,map_C,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.coe_X,transpose_C,map_X]

theorem emit_lift (φ : R →+* K) (a : R⟦X⟧) :
    emit K (embed φ (lift a)) = C (PowerSeries.map φ a) := by
  rw [emit,RingHom.comp_apply,← transpose_involution (C _)]
  congr 1
  rw [transpose_C]
  ext1 n
  rw [coeff_map,embed,coeff_map,lift,coeff_map,coeff_map,coeff_map,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_C,Polynomial.coe_C]

def equation' (E B l P Q : K⟦X⟧) (G : K⟦X⟧⟦X⟧) : Prop :=
  C E * axisD X (C E) (C B) (C l) (C P) (C Q) * G^2 +
    axisC X (C E) (C B) (C l) (C P) (C Q) * G +
    axisA X (C E) (C l) (C P) (C Q) = 0

theorem zero_at_Y {E B l P Q : K⟦X⟧} {G : K⟦X⟧⟦X⟧}
    (h : equation' E B l P Q G) : constantCoeff G = 0 := by
  unfold equation' at h
  have h' := congrArg constantCoeff h
  simpa [axisD,axisC,axisA,inactiveF,inactiveH] using h'

theorem solution_curve (φ : R →+* K) (E B l Q : R⟦X⟧)
    (he : constantCoeff E = 0) (hl : constantCoeff l = 0) :
    ∃ (P : R⟦X⟧) (G : A K), constantCoeff P = 2 ∧
      equation' (PowerSeries.map φ E) (PowerSeries.map φ B) (PowerSeries.map φ l)
        (PowerSeries.map φ P) (PowerSeries.map φ Q) (emit K G) := by
  obtain ⟨P,G,hP,hG⟩ := solve_tensor (lift E) (lift B) (lift l) (lift Q)
    (by rw [lift,← coeff_zero_eq_constantCoeff_apply,coeff_map,
      coeff_zero_eq_constantCoeff_apply,he,map_zero])
    (by rw [lift,← coeff_zero_eq_constantCoeff_apply,coeff_map,
      coeff_zero_eq_constantCoeff_apply,hl,map_zero])
  refine ⟨P,embed φ G,hP,?_⟩
  have h := congrArg (fun a => emit K (embed φ a)) hG
  simpa only [equation',axisD,axisC,axisA,inactiveF,inactiveH,map_add,map_mul,map_sub,map_one,
    map_ofNat,map_pow,map_zero,emit_X,emit_lift] using h

variable [Algebra ℚ K]

theorem log_poly (G : A K) (E : K⟦X⟧) (hE : constantCoeff E = 0)
    (hG : constantCoeff (emit K G) = 0) (n : ℕ) :
    ∃ q : Polynomial K, slice n (-logOf (1-C E*emit K G)) = q := by
  let L := 1 - lift E * G
  let ψ : Polynomial K →+* K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have hL : constantCoeff L = 1 := by
    unfold L
    rw [map_sub,map_one,map_mul,lift,← coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      coeff_map,coeff_zero_eq_constantCoeff_apply,hE,map_zero,zero_mul,sub_zero]
  have hS : constantCoeff (PowerSeries.map ψ L) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hL,map_one]
  have hZ : emit K L = 1 - C E * emit K G := by
    have h := emit_lift (RingHom.id K) E
    have he : embed (RingHom.id K) (lift E) = lift E := by
      ext1 i; rw [embed,coeff_map,Polynomial.coe_mapRingHom,Polynomial.map_id]
    rw [he,PowerSeries.map_id,id_eq] at h
    unfold L
    rw [map_sub,map_one,map_mul,h]
  have ht : constantCoeff (transpose K (PowerSeries.map ψ L)) = 1 := by
    change constantCoeff (emit K L) = 1
    rw [hZ,map_sub,map_one,map_mul,hG,mul_zero,sub_zero]
  refine ⟨coeff n (-logOf L),?_⟩
  rw [← hZ,slice,emit,RingHom.comp_apply,← transpose_log _ hS ht,
    map_neg,transpose_involution,log_map ψ _ hL,← map_neg,coeff_map]
  rfl

end Turns.ReversalMixed.Axis.Poly
