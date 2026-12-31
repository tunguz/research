import Turns.ReversalProjectionRows
import Turns.ReversalProjectionMomentsEta

/-!
# Clearing the second logarithm coefficient in the independent grading

The marker η counts just p, E and q. Move it from the scalar coefficient
ring through the two other markers, the phase algebra and the total degree.
This is a ring map on the coefficients of the Y-series, so it commutes with
the logarithm without any specialization of a formal power series at a unit.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Clear

open PowerSeries RepeatDegree
open Turns.Projection.Jet

variable {R : Type*} [CommRing R]

def rearrange (R : Type*) [CommRing R] : A R⟦X⟧ →+* PowerSeries (A R) :=
  (transpose R⟦X⟧).comp (PowerSeries.map (transpose R))

def phases (R : Type*) [CommRing R] :
    Phases (A R⟦X⟧) →+* PowerSeries (Phases (A R)) :=
  (lift (A R)).comp (pm (rearrange R))

def marker (R : Type*) [CommRing R] :
    First (A R⟦X⟧) →+* PowerSeries (First (A R)) :=
  (transpose _).comp (PowerSeries.map (phases R))

def slice (i : ℕ) (F : Double (A R⟦X⟧)) : Double (A R) :=
  coeff i (transpose _ (PowerSeries.map (marker R) F))

theorem rearrange_coeff (f : A R⟦X⟧) (d k j : ℕ) :
    coeff j (coeff k (coeff d (rearrange R f))) = coeff d (coeff j (coeff k f)) := by
  rw [rearrange,RingHom.comp_apply,coeff_transpose,coeff_map,coeff_transpose]

theorem phases_coeff (f : Phases (A R⟦X⟧)) (e : Exponents) (d k j : ℕ) :
    coeff j (coeff k ((coeff d (phases R f)).coeff e)) =
      coeff d (coeff j (coeff k (f.coeff e))) := by
  rw [phases,RingHom.comp_apply,coeff_lift,pm,AddMonoidAlgebra.coeff_mapRingHom,
    rearrange_coeff]

theorem slice_y (F : Double (A R⟦X⟧)) (d y n : ℕ) :
    coeff n (coeff y (slice d F)) = coeff d (phases R (coeff n (coeff y F))) := by
  rw [slice,coeff_transpose,coeff_map,marker,RingHom.comp_apply,coeff_transpose,coeff_map]

theorem slice_zero (F : Double (A R⟦X⟧)) :
    slice 0 F = twice (pm (twice constantCoeff)) F := by
  ext1 y; ext1 n; ext1; ext1 e; ext1 k; ext1 j
  rw [slice_y,phases_coeff]
  simp only [twice,sm,pm,coeff_map,AddMonoidAlgebra.coeff_mapRingHom,
    coeff_zero_eq_constantCoeff_apply]

theorem poly_slice {F : Double (A R⟦X⟧)} (h : Poly F) (d : ℕ) : Poly (slice d F) :=
  ((Poly.map (marker R) h).slice d)

variable (M B ρ ℓ p E q : R)

def marked : Double (A R⟦X⟧) :=
  graded (family (C M) (C B) (C ρ) (C ℓ) (X*C p) (X*C E) (X*C q))

theorem marked_zero :
    slice 0 (marked M B ρ ℓ p E q) = graded (family M B ρ ℓ 0 0 0) := by
  rw [slice_zero,marked,graded_map,family_map]
  simp

def Rn (i : ℕ) := slice i (marked M B ρ ℓ p E q)

variable [Algebra ℚ R]

def Ln (i : ℕ) := slice i (logOf (marked M B ρ ℓ p E q))

theorem poly :
    Poly (Ln M B ρ ℓ p E q 2 * graded (family M B ρ ℓ 0 0 0)^2) := by
  let f := marked M B ρ ℓ p E q
  have h : constantCoeff f = 1 := graded_constant _
  have hm : constantCoeff (PowerSeries.map (marker R) f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h,map_one]
  have hq : PowerSeries.map constantCoeff (PowerSeries.map (marker R) f) =
      graded (family M B ρ ℓ 0 0 0) := by
    rw [← transpose_constant, ← coeff_zero_eq_constantCoeff_apply]
    exact marked_zero _ _ _ _ _ _ _
  unfold Ln slice
  rw [← log_map _ _ h]
  exact positive_log hm hq (Poly.map (marker R) (graded_poly _)) (by decide)

theorem quadratic {S : Type*} [CommRing S] [Algebra ℚ S] {F : S⟦X⟧⟦X⟧}
    (h : constantCoeff F = 1) :
    2 * coeff 2 (transpose S (logOf F)) * coeff 0 (transpose S F)^2 =
      2 * coeff 2 (transpose S F) * coeff 0 (transpose S F) - coeff 1 (transpose S F)^2 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  have hd := Face.transpose_derivative (k := S) F h
  exact (Face.rows (k := S⟦X⟧) (F := transpose S F) (G := transpose S (logOf F)) hd).2

theorem cleared :
    2 * Ln M B ρ ℓ p E q 2 * graded (family M B ρ ℓ 0 0 0)^2 =
    2 * Rn M B ρ ℓ p E q 2 * graded (family M B ρ ℓ 0 0 0) -
      (Rn M B ρ ℓ p E q 1)^2 := by
  let f := marked M B ρ ℓ p E q
  have h : constantCoeff f = 1 := graded_constant _
  have hm : constantCoeff (PowerSeries.map (marker R) f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h,map_one]
  have ht := quadratic hm
  rw [log_map _ _ h] at ht
  change 2 * Ln M B ρ ℓ p E q 2 * slice 0 f ^ 2 =
    2 * Rn M B ρ ℓ p E q 2 * slice 0 f - Rn M B ρ ℓ p E q 1 ^ 2 at ht
  unfold f at ht
  rw [marked_zero] at ht
  exact ht

theorem bound (n : ℕ) :
    Bound 2 (coeff n (transpose _ (Ln M B ρ ℓ p E q 2))) := by
  let u := Filtration.variableOrder R
  let A₁ := family (C M) (C B) (C ρ) (C ℓ) (X*C p) (X*C E) (X*C q)
  have hx (a : R) : X*C a ∈ u.F 1 :=
    Ideal.mem_span_singleton.mpr (by rw [pow_one]; exact dvd_mul_right _ _)
  have hh := u.ps.ps.log_mem A₁
    (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem (hx p))))
    (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem (hx E))))
    (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem (hx q))))
  intro y e he
  by_contra! hbad
  apply Finsupp.mem_support_iff.mp he
  ext1 k; ext1 j
  rw [coeff_transpose,Ln,slice_y,phases_coeff,map_zero,map_zero]
  exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp
    (u.coeff_mem (u.ps.coeff_mem (hh y n e) k) j)) _ hbad

omit [Algebra ℚ R] in
theorem rearrange_channel (m : ℕ) (i : Fin 3) (z : ℤ) :
    rearrange R (channel (R⟦X⟧⟦X⟧) m i z) = C (channel R⟦X⟧ m i z) := by
  unfold rearrange
  have hm := map_channel (PowerSeries.map (C : R →+* R⟦X⟧)) m i z
  rw [RingHom.comp_apply,← hm]
  rw [sm,← RingHom.comp_apply (PowerSeries.map (transpose R)) (PowerSeries.map _),← PowerSeries.map_comp]
  have h : (transpose R).comp (PowerSeries.map C) = C := by
    ext1 f; exact transpose_map_C _
  rw [h,transpose_map_C]


omit [Algebra ℚ R] in
theorem phases_single (d : ℕ) (e : Exponents) (a : A R⟦X⟧) :
    coeff d (phases R (AddMonoidAlgebra.single e a)) =
      AddMonoidAlgebra.single e (coeff d (rearrange R a)) := by
  ext1; ext1 t
  rw [phases,RingHom.comp_apply,coeff_lift,pm,AddMonoidAlgebra.mapRingHom_single,
    AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,Finsupp.single_apply]
  split <;> simp

omit [Algebra ℚ R] in
theorem moments (m d : ℕ) (f : Phases (A R⟦X⟧)) :
    coeff d (rearrange R (T (channel (A R) m 0) (channel (A R) m 1) (channel (A R) m 2) f)) =
      T (channel R⟦X⟧ m 0) (channel R⟦X⟧ m 1) (channel R⟦X⟧ m 2) (coeff d (phases R f)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,map_add (phases R),map_add,map_add]
  | single e a =>
    rw [T_single,phases_single,T_single]
    simp only [map_mul,rearrange_channel,coeff_mul_C]

theorem piece_slice (n r j : ℕ) :
    Turns.Projection.Mixed.slice 2
      (piece (C M) (C B) (C ρ) (C ℓ) (X*C p) (X*C E) (X*C q) 2 r n j) =
    coeff j (transpose _ (output 2 r (coeff n (transpose _ (Ln M B ρ ℓ p E q 2))))) := by
  ext1 y
  rw [Turns.Projection.Mixed.slice_coeff,piece,coeff_transpose,projected,output,
    coeff_mk,coeff_transpose,coeff_transpose,output,coeff_mk,coeff_transpose,Ln,slice_y]
  simp only [test,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe]
  rw [← rearrange_coeff, moments]
  rfl

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Clear
