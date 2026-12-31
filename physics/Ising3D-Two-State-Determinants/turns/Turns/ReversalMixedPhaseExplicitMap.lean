import Turns.ReversalMixedPhaseExplicitDegree

/-! # Regrading commutes with the logarithmic tensor -/
noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open PowerSeries Turns.Reversal.ProjectionMoments
open Turns.Projection.Jet Turns.RepeatDegree Pole.Explicit
open Input.Formula
variable {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]

def marked (D : Input R) (ψ : R →+* S) (u : S) : Input S :=
  ⟨ψ D.a₀,ψ D.M,ψ D.B,ψ D.ρ,ψ D.ℓ,u*ψ D.p,u*ψ D.q,u*ψ D.E⟩

theorem marked_value (D : Input R) (ψ : R →+* S) (u : S) (γ : Phases S →+* U) (y t : U) :
    Input.Formula.value D (γ.comp (pm ψ)) y (γ (const u)*t) =
      Input.Formula.value (marked D ψ u) γ y t := by
  let f := γ.comp (pm ψ)
  have hv (x : R) : f (const x) = γ (const (ψ x)) := by
    simp [f,pm,const]
  have hw (i : Fin 3) : f (D.w i) = γ ((marked D ψ u).w i) := by
    simp [f,pm,const,Input.w,V,marked]
  have hs (i : Fin 3) : f (D.S i) = γ ((marked D ψ u).S i) := by
    rw [Input.S,Input.S,map_mul,map_mul,map_pow,map_pow,map_sub,map_sub,hw,hv,map_ofNat]
    simp [f,pm,W]
  have hp (i j : Fin 3) : f (D.pair i j) = γ ((marked D ψ u).pair i j) := by
    simp only [Input.pair,map_mul,map_pow,map_sub,hw]
    simp [f,pm,W]
  have hl (i : Fin 3) : L D f y i = L (marked D ψ u) γ y i := by
    simp only [L,map_sub,map_mul,hv,hw,map_pow,marked]
  have hh (i : Fin 3) : H D f y (γ (const u)*t) i = H (marked D ψ u) γ y t i := by
    simp only [H,hl,map_sub,map_mul,hv,hs,marked,scalar_const,map_mul,map_add,map_ofNat]
    ring
  have hf (i : Fin 3) : F D f y (γ (const u)*t) i = F (marked D ψ u) γ y t i := by
    simp only [F,hl,map_sub,map_add,map_mul,hv,hw,hs,marked,scalar_const,map_mul,map_add,map_ofNat]
    ring
  have ht (i j : Fin 3) : pairTerm D f y (γ (const u)*t) i j =
      pairTerm (marked D ψ u) γ y t i j := by
    simp only [pairTerm,map_mul,hv,hp,marked,scalar_const,map_mul,map_pow,map_sub,map_one]
    ring
  simp only [Input.Formula.value,delta,←show f = γ.comp (pm ψ) from rfl,hf,hh,ht]

theorem lift_const (x : A R⟦X⟧) :
    Pole.φ (A R⟦X⟧) (const (C x)) = C (C (const x)) := by
  rw [Pole.φ,RingHom.comp_apply]
  congr 1
  ext1 n
  ext1
  ext1 e
  rw [Pole.coeff_lift,const,AddMonoidAlgebra.coeff_single,Finsupp.single_apply, coeff_C]
  split_ifs <;> simp_all [const,AddMonoidAlgebra.coeff_single,coeff_C]

theorem grade_quotient (D : Input (A R)) :
    PowerSeries.map (gradeHom R) D.quotient =
      Pole.graded (marked D (PowerSeries.map (scalar R)) (val X)) := by
  have hφ : (PowerSeries.map (gradeHom R)).comp (C.comp C) =
      (Pole.φ (A R⟦X⟧)).comp (pm (PowerSeries.map (scalar R))) := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,RingHom.comp_apply,map_C,gradeHom_C]
    rfl
  rw [← value_series,Pole.value_map,hφ,map_X,map_C,gradeHom_X,Pole.graded,← marked_value]
  rw [val,lift_const,eta,← map_mul C]

def markedData (B P Q r : R) : Input (A R) :=
  data (C (C B)) (C (C P)) (C (C Q)) (C (C r)*X) (C X*X)

theorem grade_log [Algebra ℚ R] (B P Q r : R) :
    PowerSeries.map (gradeHom R) (logOf (markedData B P Q r).quotient) =
      logOf (Pole.graded (family 1 (C B) (C r) 0 (X*C P) X (X*C Q))) := by
  rw [← log_map _ _ (Input.quotient_constant _),grade_quotient]
  simp [markedData,data,marked,scalar,family,val]

end Turns.ReversalMixed.Phase.Explicit
