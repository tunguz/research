import Turns.ReversalMixedCoeff

/-! # Specializing all three coordinates along a formal curve -/

noncomputable section
namespace Turns.ReversalMixed.Implicit
open Polynomial Projection.Mixed
open scoped PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

def triLift (φ : R →+* S) : Tri R →+* Tri S :=
  mapRingHom (mapRingHom (mapRingHom φ))

theorem triLift_subst (φ : R →+* S) (x y z : R) (f : Tri R) :
    subst (φ x) (φ y) (φ z) (triLift φ f) = φ (subst x y z f) := by
  rw [subst_apply,subst_apply,value_map]
  have h : atZ (triLift φ f) (φ z) = (atZ f z).map (mapRingHom φ) := by
    ext i j
    simp only [atZ,triLift,coe_mapRingHom,Polynomial.coeff_map,coe_evalRingHom,eval_map_apply]
  rw [h]

def formalSubst (B P Q : R⟦X⟧) : Tri R →+* R⟦X⟧ :=
  (subst (Q-1) (P-2) (B-1)).comp (triLift PowerSeries.C)

theorem formalSubst_map (φ : R →+* S) (B P Q : R⟦X⟧) (f : Tri R) :
    PowerSeries.map φ (formalSubst B P Q f) =
      formalSubst (PowerSeries.map φ B) (PowerSeries.map φ P) (PowerSeries.map φ Q)
        (triLift φ f) := by
  have h : triLift (PowerSeries.map φ) (triLift PowerSeries.C f) =
      triLift PowerSeries.C (triLift φ f) := by
    ext i j k
    simp only [triLift,coe_mapRingHom,Polynomial.coeff_map,PowerSeries.map_C]
  rw [formalSubst,formalSubst,RingHom.comp_apply,RingHom.comp_apply,← triLift_subst,h]
  simp only [_root_.map_sub,_root_.map_one,_root_.map_ofNat]

variable {K : Type*} [Field K] [CharZero K]

theorem coeffSeries_eval_series (φ : R →+* K) (B P Q : R⟦X⟧)
    (m : ℕ) (i : Projection.Mixed.Degree) :
    PowerSeries.map (PowerSeries.map φ) (PowerSeries.map (formalSubst B P Q) (coeffSeries φ m i)) =
      eRow 1 (PowerSeries.map φ B) (PowerSeries.map φ P) 1 (PowerSeries.map φ Q) m i := by
  let ψ := formalSubst (PowerSeries.map φ B) (PowerSeries.map φ P) (PowerSeries.map φ Q)
  have h : PowerSeries.map (PowerSeries.map φ)
      (PowerSeries.map (formalSubst B P Q) (coeffSeries φ m i)) =
      PowerSeries.map ψ (PowerSeries.map (red φ) (coeffSeries φ m i)) := by
    ext1 n
    simp only [PowerSeries.coeff_map,formalSubst_map]
    rfl
  rw [h,coeffSeries_map]
  rw [map_eRow (R := Tri K) (S := K⟦X⟧) ψ 1 (1+C (C X)) (2+X) 1 (1+C X) m i]
  simp [ψ,formalSubst,triLift,subst]

end Turns.ReversalMixed.Implicit
