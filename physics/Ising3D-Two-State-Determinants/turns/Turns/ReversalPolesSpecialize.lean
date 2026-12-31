import Turns.ReversalPolesFusion
import Turns.ReversalPolesUniversal
import Turns.ReversalPolesSpatialLog

/-! # The finite diagonal as a simultaneous substitution -/

noncomputable section
namespace Turns.ReversalMixed.Universal
open Turns.Reversal.ProjectionMoments PowerSeries
open scoped Polynomial

variable {K S : Type*} [CommRing K] [CommRing S]
variable (φ : Phases K[X] →+* S)

def coeffMap : K[X] →+* S := φ.comp AddMonoidAlgebra.singleZeroRingHom
def scalarMap : K →+* S := (coeffMap φ).comp Polynomial.C

def baseMap : Base K →+* S⟦X⟧ :=
  Polynomial.eval₂RingHom (C.comp (coeffMap φ)) (C (coeffMap φ Polynomial.X) * X)

theorem baseMap_coeff (f : Base K) (d : ℕ) :
    coeff d (baseMap φ f) = coeffMap φ (Polynomial.X^d * f.coeff d) := by
  rw [baseMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum,Polynomial.sum_def,map_sum]
  simp only [RingHom.comp_apply,mul_pow, ← map_pow C, ← mul_assoc,← map_mul C,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp [mul_comm]
  · intro b _ h
    simp [Ne.symm h]
  · intro hn
    simp [Polynomial.notMem_support_iff.mp hn]

def mark : Phases (Base K) →+* S⟦X⟧ :=
  AddMonoidAlgebra.liftNCRingHom (baseMap φ)
    (C.toMonoidHom.comp (φ.toMonoidHom.comp (AddMonoidAlgebra.of K[X] Exponents)))
    (fun _ _ => Commute.all _ _)

theorem mark_single (e : Exponents) (c : Base K) :
    mark φ (AddMonoidAlgebra.single e c) =
      baseMap φ c * C (φ (AddMonoidAlgebra.single e 1)) := by
  rw [mark,AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem mark_const (c : Base K) :
    mark φ (const c) = baseMap φ c := by
  rw [const,mark_single,← AddMonoidAlgebra.one_def,map_one,map_one,mul_one]

theorem mark_V (j : Fin 3) : mark φ (V j) = C (φ (V j)) := by
  simp only [V,mark_single,map_one,one_mul]

theorem mark_coeff (ρ : K) (y d : ℕ) (P : Phases (Base K)) :
    coeff d (mark φ P) * scalarMap φ ρ ^ y = φ (part ρ y d P) := by
  have hP : P = P.coeff.sum fun e c => AddMonoidAlgebra.single e c := by
    ext e
    simp [Finsupp.sum,AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  conv_lhs => rw [hP]
  rw [part,Finsupp.sum,Finsupp.sum,map_sum,map_sum,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [mark_single,coeff_mul_C,baseMap_coeff,scalarMap,RingHom.comp_apply,← map_pow]
  have hs (b : K[X]) : coeffMap φ b = φ (AddMonoidAlgebra.single 0 b) := rfl
  rw [hs,hs,← map_mul,← map_mul,AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single,zero_add,add_zero,mul_one,← map_pow]
  ring_nf

def specialize (ρ : K) : PowerSeries (Phases (Base K)) →+* S⟦X⟧ :=
  (Fusion.map (scalarMap φ ρ)).comp (PowerSeries.map (mark φ))

theorem specialize_coeff (ρ : K) (m : ℕ) (F : PowerSeries (Phases (Base K))) :
    coeff m (specialize φ ρ F) = φ (diagonal ρ m F) := by
  change coeff m (Fusion.fuse (scalarMap φ ρ) (PowerSeries.map (mark φ) F)) = _
  rw [Fusion.fuse,coeff_mk,diagonal,map_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [coeff_map,mark_coeff]

theorem specialize_C (ρ : K) (r : Phases (Base K)) :
    specialize φ ρ (C r) = mark φ r := by
  rw [specialize,RingHom.comp_apply,map_C,Fusion.map_C]

theorem specialize_X (ρ : K) :
    specialize φ ρ X = C (scalarMap φ ρ) * X := by
  rw [specialize,RingHom.comp_apply,map_X,Fusion.map_X]

theorem specialize_tensor (M B ρ ℓ p E q : K) :
    specialize φ ρ (tensor M B ρ ℓ p E q) =
      Input.Formula.value (data M B ρ ℓ p E q) (mark φ) (C (scalarMap φ ρ) * X)
        (mark φ (const (t K))) := by
  have h : (specialize φ ρ).comp C = mark φ := RingHom.ext (specialize_C φ ρ)
  rw [tensor,Pole.value_map,h,specialize_C,specialize_X]

theorem diagonal_eval [Algebra ℚ K] [Algebra ℚ S]
    (M B ρ ℓ p E q : K) (m : ℕ) :
    φ (diagonal ρ m (H M B ρ ℓ p E q)) =
      coeff m (logOf (Input.Formula.value (data M B ρ ℓ p E q) (mark φ)
        (C (scalarMap φ ρ) * X) (mark φ (const (t K))))) := by
  rw [← specialize_coeff,H,Reversal.Spatial.log_comm (specialize φ ρ)
    (by simp [specialize_X]) _ (tensor_constant _ _ _ _ _ _ _),specialize_tensor]

end Turns.ReversalMixed.Universal
