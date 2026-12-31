import Turns.ReversalProjectionMap

/-!
# Moving a deformation parameter past moment extraction

A rotation of the three formal coordinates moves the deformation parameter
out of the coefficient ring and past the auxiliary and moment variables.
The projections are constant in the deformation parameter, so extraction
of one deformation coefficient commutes with each of them.
-/
noncomputable section
namespace Turns.ReversalMixed.CandidateFactors

open PowerSeries Reversal.ProjectionMoments Reversal.ProjectionMoments.Pole
  RepeatDegree Projection

variable (R : Type*) [CommRing R]

def rot : R⟦X⟧⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧⟦X⟧ :=
  (transpose _).comp (PowerSeries.map (transpose R))

theorem coeff_rot (f : R⟦X⟧⟦X⟧⟦X⟧) (d r j : ℕ) :
    coeff j (coeff r (coeff d (rot R f))) = coeff d (coeff j (coeff r f)) := by
  rw [rot, RingHom.comp_apply, coeff_transpose, coeff_map, coeff_transpose]

theorem rot_X : rot R X = C X := by
  rw [rot, RingHom.comp_apply, PowerSeries.map_X]
  simpa using transpose_map_C (X : R⟦X⟧⟦X⟧)

theorem rot_CX : rot R (C X) = C (C X) := by
  have h : transpose R X = C X := by simpa using transpose_map_C (X : R⟦X⟧)
  rw [rot, RingHom.comp_apply, PowerSeries.map_C, h, transpose_C, PowerSeries.map_C]

theorem rot_CCf (f : R⟦X⟧) :
    rot R (C (C f)) = PowerSeries.map (C.comp C) f := by
  rw [rot, RingHom.comp_apply, PowerSeries.map_C, transpose_C, transpose_C]
  ext1 n
  rw [coeff_map, coeff_map, coeff_map, RingHom.comp_apply]

theorem rot_channel (m : ℕ) (i : Fin 3) (e : ℤ) :
    rot R (channel R⟦X⟧⟦X⟧ m i e) = C (channel R⟦X⟧ m i e) := by
  rw [← Jet.map_channel (C.comp C : R →+* R⟦X⟧⟦X⟧), ← Jet.map_channel (C : R →+* R⟦X⟧)]
  have h (f : R⟦X⟧) :
      PowerSeries.map (transpose R) (Jet.sm (C.comp C) f) =
        PowerSeries.map C (Jet.sm C f) := by
    ext1 j
    simp only [Jet.sm, coeff_map, RingHom.comp_apply, transpose_C, PowerSeries.map_C]
  rw [rot, RingHom.comp_apply, h, transpose_map_C]

private theorem lift_single_coeff {S : Type*} [CommRing S]
    (e : Exponents) (a : S⟦X⟧) (d : ℕ) :
    coeff d (Pole.lift S (AddMonoidAlgebra.single e a)) =
      AddMonoidAlgebra.single e (coeff d a) := by
  ext t
  rw [coeff_lift, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split <;> simp

theorem rot_test (f : Phases R⟦X⟧⟦X⟧⟦X⟧) (m r d j : ℕ) :
    coeff j (Pole.test R⟦X⟧ m r (coeff d (Pole.lift _ (Jet.pm (rot R) f)))) =
      coeff d (coeff j (Pole.test R⟦X⟧⟦X⟧ m r f)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single e a =>
    rw [Jet.pm, AddMonoidAlgebra.mapRingHom_single, lift_single_coeff]
    change coeff j (coeff r (T _ _ _ _)) = coeff d (coeff j (coeff r (T _ _ _ _)))
    rw [T_single, T_single]
    conv_rhs => rw [← coeff_rot]
    simp only [map_mul, rot_channel, coeff_mul_C]

end Turns.ReversalMixed.CandidateFactors
