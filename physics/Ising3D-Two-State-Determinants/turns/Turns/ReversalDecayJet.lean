import Turns.ReversalDecayInitial

/-!
# The two initial rows after reduction

Clear the denominators of the Euler derivatives in the original ring.
The logarithm itself never passes through a reduction map.
-/
noncomputable section
namespace Turns.Projection.Mixed
open scoped PowerSeries Polynomial
open Polynomial Decay Decay.PoleGroup

variable {R k K : Type*} [CommRing R] [Field k] [Field K]
    (φ : R →+* K) (ρ : R →+* k) (hinj : Function.Injective φ)
    {M B P E Q : R} {j : R⟦X⟧} {f g : K⟦X⟧}

include hinj

theorem euler_of_lift (A p : R[X])
    (hf : f * ↑(A.map φ) = (↑(p.map φ) : K⟦X⟧))
    (hd : PowerSeries.map φ j = PowerSeries.X * d⁄dX f) :
    EulerRow (PowerSeries.map ρ j) (A.map ρ) (p.map ρ) := by
  have he : j * (↑(A*A) : R⟦X⟧) =
      (↑((X * derivative p)*A - p*(X * derivative A) : R[X]) : R⟦X⟧) := by
    apply PowerSeries.map_injective φ hinj
    rw [map_mul,hd,← polynomial_map_coe,← polynomial_map_coe]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, ← derivative_map]
    exact euler_fraction hf
  have he' := congrArg (PowerSeries.map ρ) he
  rw [map_mul,← polynomial_map_coe,← polynomial_map_coe] at he'
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, ← derivative_map] at he'
  exact he'

omit hinj in
private theorem factor_map (a : R) : (factor a).map φ = factor (φ a) := by
  unfold PoleGroup.factor
  rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]

omit hinj in
private theorem linear_map (P E : R) :
    (-(X*C P - C (2*E)*X^2) : R[X]).map φ =
      -(X*C (φ P) - C (2*φ E)*X^2) := by
  rw [Polynomial.map_neg,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_X,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    _root_.map_mul,_root_.map_ofNat]

omit hinj in
private theorem square_map (M B : R) :
    ((factor (M-B)*factor (M+B))^2 : R[X]).map φ =
      (factor (φ M - φ B)*factor (φ M + φ B))^2 := by
  rw [Polynomial.map_pow,Polynomial.map_mul,factor_map,factor_map,_root_.map_sub,_root_.map_add]

omit hinj in
private theorem numer_map (M B P E Q : R) :
    (-X^2 * (C (B*P)*X - factor M*C Q - C E*X*factor (M-B)) ^ 2 : R[X]).map φ =
      -X^2 * numerator (φ M) (φ B) (φ P) (φ E) (φ Q) ^ 2 := by
  simp only [numerator,Polynomial.map_mul,Polynomial.map_neg,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,factor_map,_root_.map_sub,_root_.map_mul]

theorem linear_of_lift
    (hf : f * ↑(factor (φ M)) = (↑(-(X*C (φ P) - C (2*φ E)*X^2) : K[X]) : K⟦X⟧))
    (hd : PowerSeries.map φ j = PowerSeries.X * d⁄dX f) :
    EulerRow (PowerSeries.map ρ j) (factor (ρ M)) (-(X*C (ρ P) - C (2*ρ E)*X^2)) := by
  have h := euler_of_lift φ ρ hinj (factor M) (-(X*C P - C (2*E)*X^2))
    (f := f) (by rw [factor_map,linear_map]; exact hf) hd
  rwa [factor_map,linear_map] at h

theorem square_of_lift
    (hg : g * ↑((factor (φ M - φ B)*factor (φ M + φ B))^2 : K[X]) =
      (↑(-X^2 * numerator (φ M) (φ B) (φ P) (φ E) (φ Q) ^ 2 : K[X]) : K⟦X⟧))
    (hd : PowerSeries.map φ j = PowerSeries.X * d⁄dX g) :
    EulerRow (PowerSeries.map ρ j) ((factor (ρ M - ρ B)*factor (ρ M + ρ B))^2)
      (-X^2 * numerator (ρ M) (ρ B) (ρ P) (ρ E) (ρ Q) ^ 2) := by
  have h := euler_of_lift φ ρ hinj ((factor (M-B)*factor (M+B))^2)
    (-X^2 * (C (B*P)*X - factor M*C Q - C E*X*factor (M-B)) ^ 2) (f := g) (by rw [square_map,numer_map]; exact hg) hd
  rwa [square_map,numer_map] at h

end Turns.Projection.Mixed
