import Turns.ReversalMixedAxisActual
import Turns.ReversalMixedCandidateDiagonal

/-!
# Collapsing independent perturbation variables in the zero-axis profile

The finite negative Laurent projection commutes with every coefficient
homomorphism. In particular, both power-series variables may be identified
after projection, with no specialization at a unit.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Turns.RepeatDegree CandidateFactors
open AddMonoidAlgebra (single mapRingHom mapRingHom_single)
variable {R S : Type*} [CommRing R] [CommRing S]

theorem project_map_ring (σ : R →+* S) (f : LaurentPolynomial R) :
    σ (project f) = project (mapRingHom ℤ σ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [project]
  | add a b ha hb => rw [project_add,map_add,map_add,project_add,ha,hb]
  | single e x =>
    rw [mapRingHom_single,project_single,project_single]
    split <;> simp

def flatScalar : R →+* (LaurentPolynomial R)⟦X⟧ := C.comp LaurentPolynomial.C

def flat (E B l P Q : R) : (LaurentPolynomial R)⟦X⟧ :=
  tensor X (flatScalar E) (flatScalar B) (flatScalar l) (flatScalar P) (flatScalar Q)
    (C (LaurentPolynomial.T 1)) (C (LaurentPolynomial.T (-1)))

private theorem tensor_specialize (σ : R →+* S) (x e b l p q v u : R) :
    σ (tensor x e b l p q v u) =
      tensor (σ x) (σ e) (σ b) (σ l) (σ p) (σ q) (σ v) (σ u) := by
  simp only [tensor,projected,channel,activeH,activeF,inactiveH,inactiveF,
    map_add,map_sub,map_pow,map_mul,map_one,map_ofNat]

theorem flat_constant (E B l P Q : R) : constantCoeff (flat E B l P Q) = 1 := by
  rw [flat,tensor_specialize]
  simp [tensor,projected,activeH,activeF,inactiveH,inactiveF]

theorem flat_map (σ : R →+* S) (E B l P Q : R) :
    PowerSeries.map (mapRingHom ℤ σ) (flat E B l P Q) = flat (σ E) (σ B) (σ l) (σ P) (σ Q) := by
  have hC (x : R) : mapRingHom ℤ σ (LaurentPolynomial.C x) = LaurentPolynomial.C (σ x) :=
    mapRingHom_single ..
  have hT (n : ℤ) : mapRingHom ℤ σ (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
    change mapRingHom ℤ σ (single n 1) = single n 1
    rw [mapRingHom_single,map_one]
  rw [flat,tensor_specialize,flat]
  simp only [flatScalar,RingHom.comp_apply,map_C,map_X,hC,hT]

variable [Algebra ℚ R]

theorem diag_flat (B P Q : R⟦X⟧) (e b : R) (n : ℕ) :
    diag R (project (coeff n (logOf (flat (X*C (C e)) (C B) (X*C (C b)) (C P) (C Q))))) =
      project (coeff n (logOf (flat (X*C e) B (X*C b) P Q))) := by
  rw [project_map_ring, ← coeff_map, ← log_map _ _ (flat_constant ..), flat_map]
  simp only [map_mul,diag_C,diag_X]

end Turns.ReversalMixed.Axis
