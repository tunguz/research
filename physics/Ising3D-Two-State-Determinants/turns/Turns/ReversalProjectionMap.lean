import Turns.ReversalProjectionMomentsSector

/-! # Coefficient change commutes with the complete sector projection -/
noncomputable section
namespace Turns.Projection.Jet
open PowerSeries Turns.Reversal.ProjectionMoments Pole Pole.Explicit Turns.RepeatDegree

variable {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)

abbrev pm (ψ : R →+* S) : Phases R →+* Phases S :=
  AddMonoidAlgebra.mapRingHom Exponents ψ
abbrev sm (ψ : R →+* S) := PowerSeries.map ψ
abbrev twice (ψ : R →+* S) := sm (sm ψ)

theorem lift_map (f : Phases R⟦X⟧) :
    sm (pm ψ) (lift R f) = lift S (pm (sm ψ) f) := by
  ext1 n
  ext e
  simp only [sm,pm,coeff_map,AddMonoidAlgebra.coeff_mapRingHom,coeff_lift]

theorem phi_map (f : Phases R⟦X⟧) :
    twice (pm ψ) (Pole.φ R f) = Pole.φ S (pm (sm ψ) f) := by
  rw [Pole.φ,Pole.φ,RingHom.comp_apply,RingHom.comp_apply,twice,sm,map_C,lift_map]

def change (f : Input R) : Input S :=
  ⟨ψ f.a₀,ψ f.M,ψ f.B,ψ f.ρ,ψ f.ℓ,ψ f.p,ψ f.q,ψ f.E⟩

theorem graded_map (f : Input R⟦X⟧) :
    twice (pm ψ) (graded f) = graded (change (sm ψ) f) := by
  have hx : twice (pm ψ) X = X := PowerSeries.map_X _
  have hc : twice (pm ψ) (C X) = C X := by simp [twice,sm]
  simp only [graded,Input.Formula.value,Input.Formula.delta,Input.Formula.H,
    Input.Formula.F,Input.Formula.L,Input.Formula.pairTerm,map_add,map_sub,map_mul,map_pow,
    map_one,hx,hc,phi_map]
  simp only [change,pm,Input.S,Input.w,Input.pair,V,W,const,map_add,map_sub,map_pow,map_mul,
    map_one,map_ofNat,AddMonoidAlgebra.mapRingHom_single]

theorem family_map (M B ρ ℓ p E q : R) :
    change (sm (twice ψ)) (family M B ρ ℓ p E q) =
      family (ψ M) (ψ B) (ψ ρ) (ψ ℓ) (ψ p) (ψ E) (ψ q) := by
  simp [change,sm,twice,family,val]

theorem map_channel (m : ℕ) (i : Fin 3) (j : ℤ) :
    sm ψ (channel R m i j) = channel S m i j := by
  have h : sm ψ (omegaSeries R j) = omegaSeries S j := by
    ext1 n
    rw [sm,coeff_map,omega_coeff,omega_coeff,map_pow,map_intCast]
  unfold channel
  split
  · rw [xi_eq,xi_eq]
    split <;> simp [h]
  · exact h

theorem test_map (m r : ℕ) (f : Phases R⟦X⟧) :
    ψ (test R m r f) = test S m r (pm (sm ψ) f) := by
  change ψ (coeff r (T _ _ _ f)) = coeff r (T _ _ _ _)
  rw [← coeff_map]
  congr 1
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add (pm _),map_add,ha,hb]
  | single e a =>
    rw [pm,AddMonoidAlgebra.mapRingHom_single]
    rw [T_single,T_single]
    simp only [← show sm ψ = PowerSeries.map ψ from rfl,map_mul,map_channel]

variable [Algebra ℚ R] [Algebra ℚ S] (M B ρ ℓ p E q : R)

theorem log_map_family :
    twice (pm (twice ψ)) (logOf (graded (family M B ρ ℓ p E q))) =
      logOf (graded (family (ψ M) (ψ B) (ψ ρ) (ψ ℓ) (ψ p) (ψ E) (ψ q))) := by
  rw [twice,sm, ← log_map _ _ (graded_constant _)]
  rw [← family_map,← graded_map]

theorem piece_map (m r n j : ℕ) :
    PowerSeries.map ψ (piece M B ρ ℓ p E q m r n j) =
      piece (ψ M) (ψ B) (ψ ρ) (ψ ℓ) (ψ p) (ψ E) (ψ q) m r n j := by
  ext1 y
  rw [coeff_map,piece,piece,coeff_transpose,coeff_transpose,← coeff_map]
  simp only [projected,output,coeff_mk,coeff_transpose]
  congr 1
  rw [test_map,← log_map_family]
  simp only [twice,sm,coeff_map]

theorem origin_map (N m : ℕ) :
    PowerSeries.map ψ (nonnegative M B ρ ℓ p E q N m) =
      nonnegative (ψ M) (ψ B) (ψ ρ) (ψ ℓ) (ψ p) (ψ E) (ψ q) N m := by
  ext1 y
  rw [coeff_map,coeff_nonnegative,coeff_nonnegative,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,← coeff_map,piece_map]

end Turns.Projection.Jet
