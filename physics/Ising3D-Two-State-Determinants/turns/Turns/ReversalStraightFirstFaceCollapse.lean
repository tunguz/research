import Turns.ReversalStraightFirstFaceStandard

/-! # All-orders cancellation on one active axis

At a = 0 the two inactive functionals are evaluation at one. We apply
this homomorphism to the full Laurent phase polynomial at each degree,
retaining the first phase, before taking any active moments.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Std
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree
open Joint (φ_const φ_V φ_W aux)
open Turns.Projection.Jet (twice sm pm)

variable {R : Type*} [CommRing R]

def keep : Exponents →+ Exponents where
  toFun e := (e.1,0,0)
  map_zero' := rfl
  map_add' _ _ := by simp

def collapse (R : Type*) [CommRing R] : Phases R⟦X⟧ →+* Phases R :=
  (AddMonoidAlgebra.mapDomainRingHom R keep).comp (pm constantCoeff)

theorem collapse_single (e : Exponents) (x : R⟦X⟧) :
    collapse R (AddMonoidAlgebra.single e x) = AddMonoidAlgebra.single
      (e.1,0,0) (constantCoeff x) := by
  rw [collapse,RingHom.comp_apply,pm,AddMonoidAlgebra.mapRingHom_single,
    AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single]
  rfl

def negOnly (R : Type*) [CommRing R] (i : ℤ) : R := if i < 0 then -1 else 0

theorem test_collapse (P : Phases R⟦X⟧) :
    test R 1 0 P = T (negOnly R) 1 1 (collapse R P) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
  | single e x =>
    rw [collapse_single,T_single]
    change coeff 0 (T (xi R) (omegaSeries R) (omegaSeries R)
      (AddMonoidAlgebra.single e x)) = _
    have ho (j : ℤ) : constantCoeff (omegaSeries R j) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,omega_coeff]; simp
    rw [T_single,coeff_zero_eq_constantCoeff_apply]
    simp only [map_mul,ho,negOnly,xi_eq]
    split <;> simp [ho]

def drop (R : Type*) [CommRing R] : TSeries R →+* Double R := twice (collapse R)

theorem drop_C (x : Phases R⟦X⟧) : drop R (C (C x)) = C (C (collapse R x)) := by
  simp [drop,twice,sm]

theorem drop_X : drop R X = X := PowerSeries.map_X _
theorem drop_t : drop R (C X) = C X := by simp [drop,twice,sm]

theorem drop_aux : drop R (aux R) = 0 := by
  rw [aux,drop_C,const,collapse_single,constantCoeff_X]
  simp

theorem drop_scalar (x : R) :
    drop R (Joint.scalar R x) = C (C (const x)) := by
  change drop R (C (C (AddMonoidAlgebra.single 0 (C x)))) = _
  rw [drop_C,collapse_single,constantCoeff_C]
  rfl

theorem drop_V (i : Fin 3) (h : i ≠ 0) : drop R (C (C (V i))) = 1 := by
  rw [drop_C,V,collapse_single,map_one]
  have he : (axis i).1 = 0 := by fin_cases i <;> simp_all [axis]
  rw [he]; change C (C (1 : Phases R)) = _
  simp

theorem drop_W (i : Fin 3) (h : i ≠ 0) : drop R (C (C (W i))) = 1 := by
  rw [drop_C,W,collapse_single,map_one]
  have he : (-axis i).1 = 0 := by fin_cases i <;> simp_all [axis]
  rw [he]; change C (C (1 : Phases R)) = _
  simp

variable (B q : R)
local notation "D" => data 0 0 0 B q
local notation "ψ" => Joint.φ R

theorem drop_w (i : Fin 3) (hi : i ≠ 0) :
    drop R (ψ ((D).w i)) = 0 := by
  rw [Input.w,map_sub,φ_const,φ_V,map_sub,drop_V _ hi,map_add, map_one]
  simp only [data,drop_aux,add_zero,sub_self]

theorem drop_S (i : Fin 3) (hi : i ≠ 0) :
    drop R (ψ ((D).S i)) = 4 := by
  rw [Input.S,map_mul,map_pow,map_sub,φ_const,φ_W,map_mul,map_pow,map_sub,
    drop_w _ _ i hi,map_ofNat,drop_W _ hi]
  ring

theorem H_eq (i : Fin 3) :
    drop R (Input.Formula.H D ψ X (C X) i) =
      1-X*(1-drop R (C (C (V i)))) := by
  simp only [Input.Formula.H,Input.Formula.L,Input.w,map_sub,map_mul,φ_const,φ_V,data,
    map_add,map_zero,map_one,map_ofNat,map_pow,drop_aux,drop_X,zero_mul,mul_zero,sub_zero,add_zero]
  ring

theorem F_eq (i : Fin 3) (hi : i ≠ 0) :
    drop R (Input.Formula.F D ψ X (C X) i) = 1 := by
  rw [Input.Formula.F,Input.Formula.L,map_sub ψ,map_mul ψ,map_add ψ,map_mul ψ,map_sub ψ,
    map_mul ψ,φ_const,φ_const,φ_const,φ_const,φ_const,φ_const]
  simp only [map_add,map_sub,map_mul,drop_w _ _ _ hi,drop_S _ _ _ hi,drop_t]
  simp only [data,map_zero,map_sub,map_mul,map_one,map_ofNat,map_pow,drop_aux,drop_t]
  ring

theorem pair_eq (i j : Fin 3) : Input.Formula.pairTerm D ψ X (C X) i j = 0 := by
  rw [Input.Formula.pairTerm,map_mul,φ_const]
  simp [data]

theorem drop_det :
    drop R (determinant 0 0 0 B q) = PowerSeries.map C (1-X*(1-C (V 0) : (Phases R)⟦X⟧)) := by
  have h0 : drop R (C (C (V 0))) = C (C (V 0)) := by
    rw [drop_C,V,collapse_single,map_one]; rfl
  simp only [determinant,Input.Formula.value,Input.Formula.delta,map_add,map_sub,map_mul,
    pair_eq,zero_mul,sub_zero,F_eq _ _ 1 (by decide),F_eq _ _ 2 (by decide),H_eq,
    drop_V 1 (by decide),drop_V 2 (by decide),h0,PowerSeries.map_C,PowerSeries.map_X,map_one]
  ring

theorem quiet [Algebra ℚ R] (n : ℕ) (hn : 0 < n) :
    row 0 0 0 B q 1 0 n = 0 := by
  let U : (Phases R)⟦X⟧ := 1-X*(1-C (V 0))
  have hc : constantCoeff U = 1 := by simp [U]
  have h : drop R (logOf (determinant 0 0 0 B q)) = PowerSeries.map C (logOf U) := by
    have hd := drop_det B q
    rw [drop,twice,sm] at hd ⊢
    rw [← log_map _ _ (constant _ _ _ _ _),hd,log_map _ U hc]
  ext1 j
  have e := congrArg (fun F : Double R => coeff n (coeff j F)) h
  simp only [drop,twice,sm,coeff_map,coeff_C,ite_eq_right hn.ne'] at e
  rw [row_coeff,test_collapse,e,map_zero,map_zero]

end Turns.Reversal.Straight.First.Face.Std

