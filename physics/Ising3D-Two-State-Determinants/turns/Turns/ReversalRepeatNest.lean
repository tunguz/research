import Turns.ReversalRepeatDegreeBridge
import Turns.ReversalPolesWalk
import Turns.ReversalWalkTensorMap

/-! # The two encodings of the three independent Fourier variables -/

noncomputable section
namespace Turns.RepeatDegree

open PowerSeries Axis AddMonoidAlgebra Reversal.Poles

variable {K : Type*} [Field K]

private def xyz (K : Type*) [Field K] (v : Walk.Site) : AxisRing K :=
  single (v 0) (single (v 1) (single (v 2) 1))

private def phases (K : Type*) [Field K] : Multiplicative Walk.Site →* Three K where
  toFun x := C (xyz K x.toAdd)
  map_one' := map_one C
  map_mul' x y := by
    change C (xyz K (x.toAdd+y.toAdd)) = C (xyz K x.toAdd) * C (xyz K y.toAdd)
    rw [← map_mul]
    simp only [xyz,single_mul_single,Pi.add_apply,one_mul]

def nest (K : Type*) [Field K] : Walk.Laurent (PowerSeries K) →+* Three K :=
  liftNCRingHom (PowerSeries.map embed) (phases K)
    (fun x y => mul_comm (PowerSeries.map embed x) (phases K y))

theorem nest_single (v : Walk.Site) (a : PowerSeries K) :
    nest K (single v a) = PowerSeries.map embed a * C (xyz K v) := by
  erw [nest,liftNCRingHom_single]
  rfl

private theorem project_xyz (v : Walk.Site) :
    project (xyz K v) = if v = 0 then 1 else 0 := by
  change ((((single (v 0) (single (v 1) (single (v 2) (1 : K)))).coeff 0).coeff 0).coeff 0) = _
  have he : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
    · intro h
      funext i
      fin_cases i <;> simp [h]
  by_cases hx : v 0 = 0 <;> by_cases hy : v 1 = 0 <;> by_cases hz : v 2 = 0 <;>
    simp [-LaurentPolynomial.single_eq_C_mul_T,coeff_single,he,hx,hy,hz]

theorem project_nest (p : Walk.Laurent (PowerSeries K)) : ct3 (nest K p) = p.coeff 0 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => ext1 n; simp [ct3,projectAxis,ctCoeff]
  | add x y hx hy => simp [ct3_add,hx,hy]
  | single v a =>
    rw [nest_single]
    ext1 n
    unfold ct3
    rw [← project_coeff, coeff_mul_C,PowerSeries.coeff_map,project_embed_mul,project_xyz]
    by_cases h : v = 0 <;> simp [coeff_single,h]

theorem nest_scalar (x : PowerSeries K) :
    PowerSeries.map (nest K) (ReversalTensor.scalar x) = C (PowerSeries.map embed x) := by
  change PowerSeries.map _ (C (single 0 x)) = _
  rw [map_C,nest_single,show xyz K 0 = 1 by rfl,map_one,mul_one]

theorem nest_weight (j : Fin 3) :
    PowerSeries.map (nest K) ((ReversalTensor.weight (R := PowerSeries K) true + ReversalTensor.weight (R := PowerSeries K) false) j) =
      transpose _ (pz j) := by
  rw [Pi.add_apply,ReversalTensor.weight, ReversalTensor.weight,map_add,map_mul,map_mul,
    map_X,map_C,map_C,nest_single,nest_single,map_one,one_mul,one_mul]
  have hz (b : Bool) : xyz K (Walk.step (j,b)) = axisPhase j (if b then 1 else -1) := by
    fin_cases j <;> rfl
  rw [hz,hz,pz,transpose_C,Z,map_add,ax_ray,ax_ray,map_add,map_mul,map_mul,
    map_X,map_C,map_C]
  simp only [ite_true, Bool.false_eq_true,ite_false]
  ring

theorem transpose_X {R : Type*} [CommRing R] : transpose R X = C X := by
  have h := transpose_involution (C (X : R⟦X⟧))
  rw [transpose_C, map_X] at h
  exact h

theorem transpose_lift (x : K) :
    transpose (AxisRing K) (lift K x) = C (C (embed x)) := by
  rw [lift,RingHom.comp_apply,transpose_C,scalar,RingHom.comp_apply,map_C]
  rfl

theorem nest_bond (x : Fin 6 → K) (h : K) :
    PowerSeries.map (nest K) (ReversalTensor.series (RepeatWalk.input (PowerSeries.C h) 0
      (fun i => PowerSeries.C (x i) * PowerSeries.X ^ Repeated.weight i))) =
    bondTensor (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h := by
  erw [ReversalTensor.series, bondTensor, rawTensor,
    ReversalTensor.map_invariant (R:=(Walk.Laurent (K⟦X⟧))⟦X⟧) (S:=(Three K)⟦X⟧) (PowerSeries.map (nest K)),
    ReversalTensor.map_invariant (R:=(Three K)⟦X⟧) (S:=(Three K)⟦X⟧) (transpose (AxisRing K))]
  congr 1
  · funext i
    fin_cases i <;>
      simp [Function.comp_apply,nest_scalar,Algebraic.scaled,Algebraic.params,RepeatWalk.input,
        Repeated.weight,transpose_X,transpose_lift]
  · rw [px,transpose_C,map_pow,map_X,map_pow,map_X]
  · exact funext fun i => nest_weight i

end Turns.RepeatDegree
