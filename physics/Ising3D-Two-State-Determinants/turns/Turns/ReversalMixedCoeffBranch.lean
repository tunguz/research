import Turns.ReversalMixedCoeffFormal
import Turns.ReversalMixedCoeffWeight
import Turns.ReversalMixedCandidateSum

/-!
# Zero principal parts of both branches in every total degree

Each curve has two independent formal directions. One records the
deformation of B,P,Q, the other records the explicit powers of E,ρ,ℓ.
We take their diagonal after extracting the Euler derivative, then descend
polynomiality to the integral ring by injectivity. No division by E or by
the degree of a homogeneous part enters this descent.
-/
noncomputable section
namespace Turns.ReversalMixed.CandidateFactors
open PowerSeries Finset Reversal.ProjectionMoments.Pole Projection.Mixed Implicit

variable {R : Type*} [CommRing R]

theorem poly_euler {f : R⟦X⟧} (hf : Poly f) : Poly (X * d⁄dX f) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,ha _ hn,zero_mul]

theorem branch_rows [Algebra ℚ R] (B P Q : R⟦X⟧) (E ρ ℓ : R) (j : Bool) (k h : R⟦X⟧)
    (hb : Branch j k (C ρ*X) (X*(C E*P)) (X*(C E*Q)) B) (he : 2*(X*C E) = k*(k-1))
    (hh : 2*h = 1) (hk : constantCoeff k = 1)
    (m n : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) :
    Poly (∑ i ∈ antidiagonal n, ∑ a ∈ antidiagonal i.2, ∑ b ∈ antidiagonal a.2,
      C (E^a.1 * ℓ^b.1 * ρ^b.2) * slice i.1 (eRow 1 B P 1 Q m (a.1,b.1,b.2))) := by
  rw [← eRow_diagonal]
  exact poly_euler (branch_nonnegative B (C E*P) (C E*Q) (C E) ρ ℓ j k h hb he hh hk m n hm hm3)

theorem poly_descend {S : Type*} [CommRing S] (φ : R →+* S) (hinj : Function.Injective φ)
    {f : R⟦X⟧} (hf : Poly (PowerSeries.map φ f)) : Poly f := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a, fun n hn => hinj ?_⟩
  rw [← coeff_map,ha _ hn,map_zero]

theorem branch_integral {K : Type*} [Field K] [CharZero K] (φ : R →+* K)
    (hinj : Function.Injective φ)
    (B P Q : R⟦X⟧) (E ρ ℓ : R) (j : Bool) (k h : R⟦X⟧)
    (hb : Branch j k (C ρ*X) (X*(C E*P)) (X*(C E*Q)) B) (he : 2*(X*C E) = k*(k-1))
    (hh : 2*h = 1) (hk : constantCoeff k = 1)
    (m n : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) :
    Poly (∑ i ∈ antidiagonal n, ∑ a ∈ antidiagonal i.2, ∑ b ∈ antidiagonal a.2,
      C (E^a.1 * ℓ^b.1 * ρ^b.2) *
        slice i.1 (PowerSeries.map (formalSubst B P Q) (coeffSeries φ m (a.1,b.1,b.2)))) := by
  apply poly_descend φ hinj
  simp only [map_sum,map_mul,map_C,map_pow,map_slice,coeffSeries_eval_series]
  simp only [← map_pow C,← map_mul C]
  refine branch_rows (PowerSeries.map φ B) (PowerSeries.map φ P) (PowerSeries.map φ Q)
    (φ E) (φ ρ) (φ ℓ) j (PowerSeries.map φ k) (PowerSeries.map φ h) ?_ ?_ ?_ ?_
    m n hm hm3
  · obtain ⟨hp,hq,hB⟩ := hb
    cases j <;> simpa [Branch,map_ofNat] using
      And.intro (congrArg (PowerSeries.map φ) hp)
        (And.intro (congrArg (PowerSeries.map φ) hq) (congrArg (PowerSeries.map φ) hB))
  · simpa [map_ofNat] using congrArg (PowerSeries.map φ) he
  · simpa [map_ofNat] using congrArg (PowerSeries.map φ) hh
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hk,map_one]

end Turns.ReversalMixed.CandidateFactors
