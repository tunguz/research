import Turns.ReversalMomentAxisPair
import Turns.ReversalMomentResidueShape
import Turns.ReversalMomentResidue

/-!
# From two active axes to the third-pole moments

The inactive Laurent variable occurs as ζ+ζ⁻¹. Its coefficient projection
comes after each finite sum over j. The second theorem handles the case
e=0 with no phase variable left, using the derivative argument for the tail.
-/

noncomputable section
namespace Turns.LastPole
open PowerSeries ReversalMoment

variable {K : Type*} [Field K]

def pairArg (e : K) : (Phase K)⟦X⟧ := -(C (tri (2*e) e) * X^2)

/-- The two original denominator sums, with n = j−1 and one denominator
already divided by j in the integers. -/
def pairCT (e b γ : K) (k : ℕ) : K :=
  (∑ n ∈ Finset.range k, coeff k
    ((V e b γ)^(2*(n+1)) *
      (axisA (Phase K) n).subst (pairArg e) *
      (axisB (Phase K) n).subst (pairArg e))).coeff 0

variable [CharP K 3]

theorem pairCT_expands (e b γ : K) :
    ∃ G : (Phase K)⟦X⟧, constantCoeff G = 1 ∧ F e b γ * G^2 = 1 ∧
      ∀ k : ℕ, ct (psi e b γ G) k = pairCT e b γ k := by
  let : CharP (Phase K) 3 :=
    ⟨fun n => by rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero,
      CharP.cast_eq_zero_iff K 3]⟩
  have h₃ : (3 : (Phase K)⟦X⟧) = 0 := by
    rw [← map_ofNat (C : Phase K →+* (Phase K)⟦X⟧) 3]
    have h : (3 : Phase K) = 0 := by simpa using CharP.cast_eq_zero (Phase K) 3
    rw [h, map_zero]
  have hD : 1 - 4*pairArg e = D e := by
    rw [show (4 : (Phase K)⟦X⟧) = 3+1 by ring, h₃, zero_add, one_mul,
      pairArg, sub_neg_eq_add, D]
  obtain ⟨g,hg,hf,he⟩ := pair_series (a := pairArg e) (V := V e b γ)
    (by simp [pairArg]) (by simp [V])
  rw [hD] at hf he
  refine ⟨g,hg,hf,fun k => ?_⟩
  rw [ct, psi, he]
  rfl

private theorem product_at_zero {R : Type*} [CommRing R] (n : ℕ) :
    (axisA R n).subst (0 : R⟦X⟧) * (axisB R n).subst (0 : R⟦X⟧) =
      C (pairNum n : R) := by
  rw [axis_pair_subst n (W := (1 : R⟦X⟧)) (by simp) (by simp), one_pow, mul_one]

omit [CharP K 3] in
private theorem pairCT_zero (b γ : K) (k : ℕ) :
    pairCT 0 b γ k =
      ∑ n ∈ Finset.range k, coeff k ((X * (C b + C γ * X))^(2*(n+1)) *
        (axisA K n).subst (0 : K⟦X⟧) * (axisB K n).subst (0 : K⟦X⟧)) := by
  let ι := (LaurentPolynomial.C : K →+* Phase K)
  have ha : pairArg (0 : K) = 0 := by simp [pairArg, tri]
  have hv : V 0 b γ = PowerSeries.map ι (X * (C b + C γ * X)) := by
    rw [V, map_mul, map_add, map_mul, map_X, map_C, map_C]
    simp only [tri, mul_zero, add_zero, neg_zero, AddMonoidAlgebra.single_zero,
      LaurentPolynomial.single_eq_C]
    dsimp [ι]
    ring
  have hs : (∑ n ∈ Finset.range k, coeff k
      ((V 0 b γ)^(2*(n+1)) * (axisA (Phase K) n).subst (pairArg 0) *
        (axisB (Phase K) n).subst (pairArg 0))) =
      ι (∑ n ∈ Finset.range k, coeff k ((X * (C b + C γ * X))^(2*(n+1)) *
        (axisA K n).subst (0 : K⟦X⟧) * (axisB K n).subst (0 : K⟦X⟧))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [ha, mul_assoc, product_at_zero,
      mul_assoc ((X * (C b + C γ * X))^_), product_at_zero, ← coeff_map,
      map_mul (PowerSeries.map ι), map_pow (PowerSeries.map ι), map_C, map_natCast ι, hv]
  rw [pairCT, hs]
  exact (LaurentPolynomial.C_apply _ _).trans (ite_eq_left rfl)

/-- At e=0 the eventual vanishing of the original pair sums in the two
nonzero congruence classes already forces both remaining residues to vanish. -/
theorem tail_zero_of_pairCT (b γ : K)
    (h : ∃ N : ℕ, ∀ k ≥ N, ¬ 3 ∣ k → pairCT 0 b γ (k+2) = 0) :
    b = 0 ∧ γ = 0 := by
  obtain ⟨G,_,hf,he⟩ := pair_series (a := (0 : K⟦X⟧))
    (V := X * (C b + C γ * X)) (by simp) (by simp)
  rw [mul_zero, sub_zero, one_pow] at hf he
  apply tail_zero b γ G hf
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun k hk hn => (he (k+2)).trans
    ((pairCT_zero b γ (k+2)).symm.trans (hN k hk hn))⟩

end Turns.LastPole
