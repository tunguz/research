import Turns.ReversalStraightBridge
import Turns.ReversalPolesMixedRows

/-!
# Integral six-variable Taylor coefficients of the normalized pressure

The six variables in chart order are p, E, ℓ+2q, B, q and ρ.  At fixed
pressure degree the radial normalization of the repeated walk is a
polynomial. Substituting the six coordinates commutes with coefficient
extension, including noninjective maps. The factor 1/2 is already in
`Raw.column`. Negation gives the convention of the straight chart.
-/

noncomputable section
namespace Turns.Reversal.Straight.Taylor

open Poles Poles.RepeatWalk ReversalMixed MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The coefficient polynomial before evaluation at the straight chart.
At n=0 the Euler derivative vanishes identically. -/
def poly (v : R) (n : ℕ) : MvPolynomial (Fin 6) R :=
  if n = 0 then 0 else -eval ![1, X 5, X 2 - 2*X 4]
    (Raw.column (C v) 1 (X 3) (X 0) (X 1) (X 4) n)

theorem map_normalize (f : R →+* S) (n : ℕ) (P : MvPolynomial (Fin 6) R)
    (w : Fin 6 → Raw.Poly R) :
    MvPolynomial.map f (Raw.normalize n P w) =
      Raw.normalize n (MvPolynomial.map f P) (MvPolynomial.map f ∘ w) := by
  rw [Raw.normalize, map_sum, Raw.normalize]
  simp only [map_mul, map_pow, map_C, map_X, Finsupp.prod, map_prod, Function.comp_apply]
  simp only [← coeff_map f]
  symm
  refine Finset.sum_subset (support_map_subset f P) ?_
  intro d _ hd
  rw [notMem_support_iff.mp hd, map_zero, zero_mul, zero_mul]

theorem map_column (f : R →+* S) (v M B P E Q : R) (n : ℕ) :
    MvPolynomial.map f (Raw.column v M B P E Q n) =
      Raw.column (f v) (f M) (f B) (f P) (f E) (f Q) n := by
  rw [Raw.column, map_mul, map_C, map_normalize, ← Polynomial.coeff_map,
    map_integral_apply, Raw.column]
  have hu : MvPolynomial.map f ∘ Raw.chart v M B P E Q =
      Raw.chart (f v) (f M) (f B) (f P) (f E) (f Q) := by
    funext i
    fin_cases i <;> simp [Raw.chart]
  rw [hu]

theorem map_poly (f : R →+* S) (v : R) (n : ℕ) :
    MvPolynomial.map f (poly v n) = poly (f v) n := by
  by_cases h : n = 0
  · simp [poly, h]
  rw [poly, ite_eq_right h, map_neg, map_eval, map_column, poly, ite_eq_right h]
  have hz : MvPolynomial.map f ∘ (![1, X 5, X 2 - 2*X 4] : Fin 3 → MvPolynomial (Fin 6) R) =
      ![1, X 5, X 2 - 2*X 4] := by
    funext i
    fin_cases i <;> simp
  simp only [hz, map_C, map_one, map_X]

/-- Evaluation gives the single normalized mixed column, with the last
chart coordinate converted back from ℓ+2q to ℓ. -/
theorem eval_poly (v : R) (n : ℕ) (hn : n ≠ 0) (a : Fin 6 → R) :
    eval a (poly v n) = -eval ![1,a 5,a 2-2*a 4]
      (Raw.column v 1 (a 3) (a 0) (a 1) (a 4) n) := by
  rw [poly, ite_eq_right hn, map_neg, map_eval, map_column]
  have hz : eval a ∘ (![1, X 5, X 2 - 2*X 4] : Fin 3 → MvPolynomial (Fin 6) R) =
      ![1, a 5, a 2 - 2*a 4] := by
    funext i
    fin_cases i <;> simp
  simp only [hz, eval_C, map_one, eval_X]

variable {K : Type*} [NormedField K]

/-- Only finitely many words survive in each pressure degree. -/
theorem hasSum_eval (f : MvPolynomial (Fin 6) K) (a : Point K) :
    HasSum (fun d : Exp ↦ mono a d * f.coeff (Finsupp.equivFunOnFinite.symm d))
      (eval a f) := by
  let e : Exp ≃ (Fin 6 →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have h (d : Exp) : mono a d * f.coeff (Finsupp.equivFunOnFinite.symm d) =
      f.coeff (e d) * (e d).prod (fun j n ↦ a j ^ n) := by
    rw [Finsupp.prod_pow, mul_comm]
    rfl
  simp_rw [h]
  rw [eval_eq]
  exact e.hasSum_iff.mpr (hasSum_sum_of_ne_finset_zero
    (f := fun d ↦ f.coeff d * d.prod (fun j n ↦ a j ^ n))
    (s := f.support) fun d dh ↦ by simp [notMem_support_iff.mp dh])

variable [IsUltrametricDist K] [CharZero K] {Q : ℚ}

omit [CharZero K] in
theorem coeff_bound (v : integers K) (hv : 2*v=1) (n : ℕ) (d : Exp) :
    ‖(poly ((2:K)⁻¹) n).coeff (Finsupp.equivFunOnFinite.symm d)‖ ≤ 1 := by
  have he : ((2:K)⁻¹) = (integers K).subtype v := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [map_mul,map_ofNat,map_one] using congrArg (integers K).subtype hv
  rw [he, ← map_poly, coeff_map]
  exact ((poly v n).coeff _).property

private theorem charge (x : RepeatScaled Q K) (μ : integers K) (hm : μ*x.M = 1) :
    let u := chart x μ
    let z := ![1, u 5, u 2 - 2*u 4]
    (fun i ↦ z 1 ^ Repeated.weight i * eval z
      (Raw.chart ((2:K)⁻¹) 1 (u 3) (u 0) (u 1) (u 4) i)) =
      repeatTuple x.U x.V x.W := by
  have hμ : (μ : K) * (x.M : K) = 1 := congrArg (integers K).subtype hm
  have ht : ((2 : integers K) : K) = 2 := map_ofNat (integers K).subtype 2
  funext i
  fin_cases i <;>
    simp [ht, Repeated.weight, Raw.chart, chart, repeatTuple, x.a, x.b, x.d, x.e, x.g,
      x.i, ReversalMixed.p, ReversalMixed.q, ReversalMixed.l]
  · linear_combination (x.ρ:K)*x.B*hμ
  · linear_combination (x.ρ:K)*(x.D-x.M : K)*hμ
  · linear_combination (x.ρ:K)^2*x.E*((μ:K)*x.M+1)*hμ
  · linear_combination (x.ρ:K)*x.G*hμ
  · linear_combination (x.ρ:K)*x.I*hμ

private theorem weighted_eval (x : RepeatScaled Q K) (μ : integers K) (hm : μ*x.M = 1)
    (n : ℕ) (hn : n ≠ 0) :
    chart x μ 5 ^ n * eval (chart x μ) (poly ((2:K)⁻¹) n) =
      -((2:K)⁻¹) * ((Q:K) * Pressure.z (2*n) * x.s^(2*n)) := by
  let u := chart x μ
  let z : Fin 3 → K := ![1,u 5,u 2-2*u 4]
  have hr : eval (repeatTuple x.U x.V x.W) ((W K n).coeff 0) =
      (Q:K) * Pressure.z (2*n) * x.s^(2*n) := by
    have hh := input_eq (Raw.input x)
    rw [x.det, sub_self] at hh
    rw [← Polynomial.eval₂_at_zero, W_eval n hn, hh, ← eval_reduced _ _ _ x.rows.reversal,
      x.rows.equation _ (by omega)]
  have he := Raw.normalize_eval n ((W K n).coeff 0)
    (Raw.chart ((2:K)⁻¹) 1 (u 3) (u 0) (u 1) (u 4)) (tensorWalk.weights n) z
  rw [charge x μ hm, hr] at he
  rw [eval_poly _ n hn, Raw.column, map_mul, eval_C, mul_neg, mul_left_comm, neg_mul]
  exact congrArg (fun b ↦ -((2:K)⁻¹ * b)) he

/-- Recovery of every derivative coefficient, after replacing the radius ρ
by ρM and dividing the pressure scale by M. -/
theorem eval_target (x : RepeatScaled Q K) (μ : integers K) (hm : μ*x.M = 1) (n : ℕ) :
    eval (chart x μ) (poly ((2:K)⁻¹) n) =
      target (((Q:K)/2)/2) ((μ:K)*x.y) n := by
  by_cases hn : n = 0
  · have h0 : Pressure.z 0 = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [Pressure.z_cast]
      norm_num
    simp [hn, poly, target, h0]
  have hμ : (μ : K) * (x.M : K) = 1 := congrArg (integers K).subtype hm
  have hM : (x.M : K) ≠ 0 := by
    intro h0
    simp [h0] at hμ
  have hr : chart x μ 5 = (x.ρ : K) * x.M := rfl
  have hu : chart x μ 5 ≠ 0 := hr.symm ▸ mul_ne_zero x.rho_ne hM
  have hy : chart x μ 5 * ((μ:K)*x.y) = x.s^2 := by
    rw [hr, mul_comm (μ:K), x.y_eq, mul_mul_mul_comm, mul_comm (x.M:K), hμ,
      mul_one, mul_div_cancel₀ _ x.rho_ne]
  apply mul_left_cancel₀ (pow_ne_zero n hu)
  rw [weighted_eval x μ hm n hn, target, mul_left_comm (chart x μ 5 ^ n), ← mul_pow, hy,
    pow_mul]
  ring

theorem trace (x : RepeatScaled Q K) (μ : integers K) (hm : μ*x.M = 1) (n : ℕ) :
    HasSum (fun d : Exp ↦ mono (chart x μ) d *
      (poly ((2:K)⁻¹) n).coeff (Finsupp.equivFunOnFinite.symm d))
      (target (((Q:K)/2)/2) ((μ:K)*x.y) n) := by
  rw [← eval_target x μ hm n]
  exact hasSum_eval _ _

end Turns.Reversal.Straight.Taylor
