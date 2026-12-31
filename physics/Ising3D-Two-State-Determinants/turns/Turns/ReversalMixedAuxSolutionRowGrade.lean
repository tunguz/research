import Turns.ReversalMixedAuxSolutionRowTensor
import Turns.ReversalMixedCandidateDiagonal

/-!
# Introducing a total-degree marker without specializing a series at 1

The map multiplies both formal variables by a third indeterminate. The
coefficient of bidegree (a,l) acquires exactly degree a+l in the marker.
-/

noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Turns.RepeatDegree Projection.Jet.Face
open AddMonoidAlgebra (single)
variable {R : Type*} [CommRing R]

def tag (R : Type*) [CommRing R] : R⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧⟦X⟧ :=
  (transpose R⟦X⟧).comp ((PowerSeries.map (transpose R)).comp
    ((rescale (C X)).comp (PowerSeries.map ((rescale X).comp (PowerSeries.map C)))))

theorem tag_coeff (f : R⟦X⟧⟦X⟧) (a l : ℕ) :
    coeff l (coeff a (coeff (a+l) (tag R f))) = coeff l (coeff a f) := by
  simp only [tag,RingHom.comp_apply,coeff_transpose,coeff_map,coeff_rescale]
  rw [← map_pow,coeff_C_mul,coeff_rescale,coeff_map,← mul_assoc,← pow_add,coeff_mul_C,
    coeff_X_pow_self,one_mul]

theorem tag_X : tag R X = X * C X := by
  simp only [tag,RingHom.comp_apply,map_X,rescale_X,map_mul,map_C,
    transpose_X,transpose_CX]

private theorem rescale_C (u v : R) : rescale u (C v) = C v := by
  ext1 n
  rw [coeff_rescale,coeff_C]
  split
  · subst n; simp
  · simp

theorem tag_CX : tag R (C X) = X * C (C X) := by
  simp only [tag,RingHom.comp_apply,map_X,map_C,rescale_X,rescale_C,map_mul,
    transpose_X,transpose_CX,transpose_CC]

theorem tag_CC (x : R) : tag R (C (C x)) = C (C (C x)) := by
  simp only [tag,RingHom.comp_apply,map_C,rescale_C,transpose_CC]

def gradePhase (R : Type*) [CommRing R] :
    LaurentPolynomial R⟦X⟧⟦X⟧ →+* (LaurentPolynomial R⟦X⟧⟦X⟧)⟦X⟧ :=
  AddMonoidAlgebra.liftNCRingHom ((PowerSeries.map LaurentPolynomial.C).comp (tag R))
    (C.toMonoidHom.comp (AddMonoidAlgebra.of _ ℤ)) (fun _ _ => Commute.all _ _)

theorem grade_single (e : ℤ) (x : R⟦X⟧⟦X⟧) :
    gradePhase R (single e x) = PowerSeries.map LaurentPolynomial.C (tag R x) * C (LaurentPolynomial.T e) := by
  rw [gradePhase,AddMonoidAlgebra.liftNCRingHom_single]; rfl

theorem grade_C (x : R⟦X⟧⟦X⟧) :
    gradePhase R (LaurentPolynomial.C x) = PowerSeries.map LaurentPolynomial.C (tag R x) := by
  change gradePhase R (single 0 x) = _
  rw [grade_single]; simp

theorem grade_T (e : ℤ) :
    gradePhase R (LaurentPolynomial.T e) = C (LaurentPolynomial.T e) := by
  change gradePhase R (single e 1) = _
  rw [grade_single,map_one,map_one,one_mul]

theorem project_grade (f : LaurentPolynomial R⟦X⟧⟦X⟧) (n : ℕ) :
    project (coeff n (gradePhase R f)) = coeff n (tag R (project f)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [project]
  | add a b ha hb => rw [map_add,map_add,project_add,project_add,map_add,map_add,ha,hb]
  | single e x =>
    rw [grade_single,coeff_mul_C,coeff_map,project_single]
    change project (single (0:ℤ) (coeff n (tag R x)) * single e 1) = _
    rw [AddMonoidAlgebra.single_mul_single,zero_add,mul_one,project_single]
    split <;> simp

def phi1 : R →+* (LaurentPolynomial R)⟦X⟧ := C.comp LaurentPolynomial.C

def baseTensor (B P Q : R) : (LaurentPolynomial R⟦X⟧⟦X⟧)⟦X⟧ :=
  tensor X (phi1 X) (phi1 (C (C B))) (phi1 (C X))
    (phi1 (C (C P))) (phi1 (C (C Q))) (C (LaurentPolynomial.T 1))
    (C (LaurentPolynomial.T (-1)))

theorem tensor_map {S : Type*} [CommRing S] (φ : R →+* S) (x e b l p q v u : R) :
    φ (tensor x e b l p q v u) =
      tensor (φ x) (φ e) (φ b) (φ l) (φ p) (φ q) (φ v) (φ u) := by
  simp only [tensor,projected,channel,activeH,activeF,inactiveH,inactiveF,
    map_add,map_sub,map_pow,map_mul,map_one,map_ofNat]

theorem baseTensor_constant (B P Q : R) : constantCoeff (baseTensor B P Q) = 1 := by
  rw [baseTensor,tensor_map]
  simp [tensor,projected,activeH,activeF,inactiveH,inactiveF]

theorem grade_tensor (B P Q : R) :
    PowerSeries.map (gradePhase R) (baseTensor B P Q) = rawTensor B P Q := by
  rw [baseTensor,rawTensor,tensor_map]
  simp only [phi1,phi,RingHom.comp_apply,map_X,map_C,grade_T,grade_C,tag_CC,tag_CX,tag_X,map_mul]

end Turns.ReversalMixed.Axis
