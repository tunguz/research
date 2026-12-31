import Turns.ReversalMixedRaw
import Turns.ReversalProjectionRowMatch

/-!
# Integral three-variable coefficients for the mixed Euler rows

The parameters here are the indeterminates P−2, Q−1 and B−1. Integrality
is proved before specialization, so one lift works for every choice of
these parameters, including their images in quotient rings.
-/
noncomputable section

namespace Turns.Projection.Mixed
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)

theorem map_slice (d : ℕ) (f : R⟦X⟧⟦X⟧) :
    PowerSeries.map ψ (slice d f) = slice d (PowerSeries.map (PowerSeries.map ψ) f) := by
  ext1 n
  rw [coeff_map,slice_coeff,slice_coeff,coeff_map,coeff_map]

theorem map_euler (g : R⟦X⟧) :
    PowerSeries.map ψ (X * d⁄dX g) = X * d⁄dX (PowerSeries.map ψ g) := by
  rw [map_mul,map_X]
  congr 1
  ext1 n
  rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]

variable [Algebra ℚ R] [Algebra ℚ S] (M B P E Q : R)

theorem map_row (m : ℕ) (i : Degree) :
    PowerSeries.map ψ (row M B P E Q m i) =
      row (ψ M) (ψ B) (ψ P) (ψ E) (ψ Q) m i := by
  rw [row,row,map_slice,map_slice,map_slice,packed,packed,Jet.origin_map]
  simp

theorem map_eRow (m : ℕ) (i : Degree) :
    PowerSeries.map ψ (eRow M B P E Q m i) =
      eRow (ψ M) (ψ B) (ψ P) (ψ E) (ψ Q) m i := by
  rw [eRow,eRow,map_euler,map_row]

end Turns.Projection.Mixed

namespace Turns.ReversalMixed.Implicit
open Polynomial Projection.Mixed Reversal.ProjectionMoments.Pole
variable {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)

theorem red_inj (hinj : Function.Injective φ) : Function.Injective (red φ) := by
  exact Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ hinj))

theorem subst_red (x y z : R) (f : Tri R) :
    subst (φ x) (φ y) (φ z) (red φ f) = φ (subst x y z f) := by
  rw [subst_apply,subst_apply,value_map]
  have h : atZ (red φ f) (φ z) = (atZ f z).map (mapRingHom φ) := by
    ext i j
    simp only [atZ,red,coe_mapRingHom,Polynomial.coeff_map,coe_evalRingHom,eval_map_apply]
  rw [h]

private theorem lift_eRow {R' S : Type*} [CommRing R'] [CommRing S] [Algebra ℚ S]
    (ψ : R' →+* S) (B P Q : R') (m : ℕ) (i : Projection.Mixed.Degree) :
    ∃ f : PowerSeries R', PowerSeries.map ψ f = eRow 1 (ψ B) (ψ P) 1 (ψ Q) m i := by
  have h := eRow_mem 1 (ψ B) (ψ P) 1 (ψ Q) ψ.range
    ψ.range.one_mem ⟨_,rfl⟩ ⟨_,rfl⟩ ψ.range.one_mem ⟨_,rfl⟩ m i
  have he (n : ℕ) : ∃ a : R', ψ a =
      PowerSeries.coeff n (eRow 1 (ψ B) (ψ P) 1 (ψ Q) m i) :=
    mem_psRing.mp h n
  choose a ha using he
  exact ⟨PowerSeries.mk a,PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,ha]⟩

variable [CharZero K]

theorem coeffSeries_exists (m : ℕ) (i : Projection.Mixed.Degree) :
    ∃ f : PowerSeries (Tri R), PowerSeries.map (red φ) f =
      eRow (1:Tri K) (1+C (C X)) (2+X) 1 (1+C X) m i := by
  have h := lift_eRow (R' := Tri R) (S := Tri K) (red φ) (1+C (C X)) (2+X) (1+C X) m i
  rw [show red φ (1+C (C X))=1+C (C X) by simp [red],
      show red φ (2+X)=2+X by simp [red],
      show red φ (1+C X)=1+C X by simp [red]] at h
  exact h

def coeffSeries (m : ℕ) (i : Projection.Mixed.Degree) : PowerSeries (Tri R) :=
  (coeffSeries_exists φ m i).choose

theorem coeffSeries_map (m : ℕ) (i : Projection.Mixed.Degree) :
    PowerSeries.map (red φ) (coeffSeries φ m i) =
      eRow (1:Tri K) (1+C (C X)) (2+X) 1 (1+C X) m i :=
  (coeffSeries_exists φ m i).choose_spec

theorem coeffSeries_local (hinj : Function.Injective φ) (m : ℕ) (hm : m ≤ 3)
    (i : Projection.Mixed.Degree) :
    Decay.Localized (D (1:Tri R) (1+C (C X)) m) (coeffSeries φ m i) := by
  apply Decay.Localized.of_map (R := Tri R) (S := Tri K) (φ := red φ) (red_inj φ hinj)
  rw [D_map (R := Tri R) (S := Tri K) (red φ) 1 (1+C (C X)) m,coeffSeries_map]
  rw [show red φ 1=1 by simp [red],show red φ (1+C (C X))=1+C (C X) by simp [red]]
  exact (row_local (1:Tri K) (1+C (C X)) (2+X) 1 (1+C X) m hm i).euler

theorem coeffSeries_eval_map (B P Q : R) (m : ℕ) (i : Projection.Mixed.Degree) :
    PowerSeries.map φ (PowerSeries.map (subst (Q-1) (P-2) (B-1)) (coeffSeries φ m i)) =
      eRow 1 (φ B) (φ P) 1 (φ Q) m i := by
  have h : PowerSeries.map φ (PowerSeries.map (subst (Q-1) (P-2) (B-1)) (coeffSeries φ m i)) =
      PowerSeries.map (subst (φ (Q-1)) (φ (P-2)) (φ (B-1)))
        (PowerSeries.map (red φ) (coeffSeries φ m i)) := by
    ext1 n
    simp only [PowerSeries.coeff_map,subst_red]
  rw [h,coeffSeries_map]
  rw [map_eRow (subst (φ (Q-1)) (φ (P-2)) (φ (B-1))) (1:Tri K) (1+C (C X)) (2+X) 1 (1+C X) m i]
  simp [subst,_root_.map_ofNat]

theorem coeffSeries_eval (hinj : Function.Injective φ)
    (B P Q : R) (m : ℕ) (i : Projection.Mixed.Degree) :
    PowerSeries.map (subst (Q-1) (P-2) (B-1)) (coeffSeries φ m i) =
      liftRow φ 1 B P 1 Q m i := by
  apply PowerSeries.map_injective φ hinj
  rw [coeffSeries_eval_map,liftRow_map,thermal,map_one]

end Turns.ReversalMixed.Implicit
