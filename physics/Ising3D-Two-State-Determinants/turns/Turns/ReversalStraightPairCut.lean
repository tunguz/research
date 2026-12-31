import Turns.ReversalStraightPair
import Turns.ReversalStraightFirstFaceCollapse
import Turns.ReversalStraightConvPick

/-!
# Collapse onto one active axis before taking the second variation

At zero radial order the two inactive axes evaluate at one and the
active axis projects onto all strictly negative powers. We make this
reduction before forming the formal logarithm.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Pair

open PowerSeries ProjectionMoments ProjectionMoments.Pole Pole.Explicit
open Turns.Projection.Jet RepeatDegree

variable {R : Type*} [CommRing R]

def cut (R : Type*) [CommRing R] : Phases (A R) →+* Phases R⟦X⟧ :=
  (pm C).comp ((Std.collapse R).comp (pm (sm constantCoeff)))

theorem cut_single (e : Exponents) (x : A R) :
    cut R (AddMonoidAlgebra.single e x) =
      AddMonoidAlgebra.single (e.1,0,0) (C (Scale.cc R x)) := by
  simp only [cut,RingHom.comp_apply,pm,AddMonoidAlgebra.mapRingHom_single,Std.collapse_single]
  congr 2

theorem cut_test (x : Phases (A R)) :
    test R 1 0 (cut R x) = constantCoeff (test R⟦X⟧ 1 0 x) := by
  rw [test_map,Std.test_collapse,Std.test_collapse]
  congr 1
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single e a =>
    rw [cut_single,Std.collapse_single,constantCoeff_C,pm,AddMonoidAlgebra.mapRingHom_single,
      Std.collapse_single,← coeff_zero_eq_constantCoeff_apply,sm,coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    rfl

def core (R : Type*) [CommRing R] : Double (A R) →+* TSeries R := twice (cut R)

theorem core_t : core R (C X) = C X := by simp [core,twice,sm]
theorem core_Y : core R X = X := PowerSeries.map_X _

theorem lift_single (e : Exponents) (u : A R) :
    lift (A R) (AddMonoidAlgebra.single e (C u)) = C (AddMonoidAlgebra.single e u) := by
  ext1 n
  ext j
  rw [coeff_lift,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,coeff_C]
  split_ifs <;> simp_all [AddMonoidAlgebra.coeff_single,coeff_C]

theorem core_phase (e : Exponents) (u : A R) :
    core R (φ (A R) (AddMonoidAlgebra.single e (C u))) =
       C (C (AddMonoidAlgebra.single (e.1,0,0) (C (Scale.cc R u)))) := by
  rw [φ,RingHom.comp_apply,lift_single,core,twice,sm,map_C,map_C,cut_single]

theorem core_V (i : Fin 3) : core R (φ (A R) (V i)) = if i = 0 then C (C (V 0)) else 1 := by
  rw [V,← map_one (C : A R →+* _),core_phase,map_one,map_one]
  fin_cases i <;> simp [axis,V] <;>
    change (C (C (1 : Phases R⟦X⟧)) : TSeries R) = 1 <;> simp

theorem core_W (i : Fin 3) : core R (φ (A R) (W i)) = if i = 0 then C (C (W 0)) else 1 := by
  rw [W,← map_one (C : A R →+* _),core_phase,map_one,map_one]
  fin_cases i <;> simp [axis,W] <;>
    change (C (C (1 : Phases R⟦X⟧)) : TSeries R) = 1 <;> simp

open Input.Formula

theorem core_scal (u : A R) :
    core R (scalar (φ (A R)) (C u)) = C (C (const (C (Scale.cc R u)))) :=
  core_phase 0 u

theorem core_X :
    core R (scalar (φ (A R)) X) = C X := by
  have he : lift (A R) (const X) = X := by
    ext1 n
    ext i
    rw [coeff_lift,const,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases h : (0 : Exponents) = i
    · subst i
      simp [coeff_X,AddMonoidAlgebra.one_def]
      split <;> simp
    · simp [h, coeff_X]
      split <;> simp [AddMonoidAlgebra.one_def,h]
  rw [← scalar_const,φ,RingHom.comp_apply,he,core_t]

theorem core_val (x : R) :
    core R (scalar (φ (A R)) (val x)) = C (C (const (C x))) := by
  rw [val,core_scal]; simp [Scale.cc]

theorem core_aux :
    core R (scalar (φ (A R)) (C (C X) * X)) = 0 := by
  rw [map_mul,map_mul,core_scal]
  simp [Scale.cc,const]

end Turns.Reversal.Straight.First.Face.Pair
