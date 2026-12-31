import Turns.ReversalRepeatDegree
import Turns.ReversalRepeatScale
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The repeated pole, from tensor identities to the strict scale

The identities below specify how the two graded coefficient tables are
read from the determinant. Their right sides are computed from all six
indeterminates and three independent Laurent axes. We use infinite-field
polynomial extensionality only *before* reducing any row.
-/

namespace Turns.Repeated

open MvPolynomial RepeatDegree

variable {K : Type*} [NormedField K] [CharZero K]

abbrev NormRow (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

def TensorWalk (W : ℕ → Row K) : Prop :=
  ∀ (n m : ℕ) (x : Fin 6 → K),
    eval x (weightedHomogeneousComponent weight m ((W n).coeff 0)) =
      -(n : K) / 3 * PowerSeries.coeff (2*n)
        (ct3 (PowerSeries.coeff m (PowerSeries.logOf
          (tensor (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))))

def TensorNorm (N : ℕ → NormRow K) : Prop :=
  ∀ (n m : ℕ) (x : Fin 6 → K),
    eval x (weightedHomogeneousComponent weight m (N n)) =
      PowerSeries.coeff (2*n)
        (PowerSeries.coeff m (normSeries
          (tensor (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))

theorem support_bound {n : ℕ} {f : NormRow K}
    (hz : ∀ m < n, ∀ x, eval x (weightedHomogeneousComponent weight m f) = 0) :
    ∀ d ∈ f.support, n ≤ Finsupp.weight weight d := by
  intro d hd
  by_contra! h
  have he : weightedHomogeneousComponent weight (Finsupp.weight weight d) f = 0 :=
    MvPolynomial.funext (fun x => (hz _ h x).trans (map_zero _).symm)
  have hd' := coeff_weightedHomogeneousComponent (w := weight) (Finsupp.weight weight d) f d
  rw [he, ite_eq_left rfl] at hd'
  exact (mem_support_iff.mp hd) (by simpa using hd'.symm)

theorem TensorWalk.weights {W : ℕ → Row K} (ht : TensorWalk W) : WeightRows W := by
  intro n
  apply support_bound
  intro m hm x
  rw [ht n m x, log_bound _ _ _ _ _ _ hm, mul_zero]

theorem TensorNorm.weights {N : ℕ → NormRow K} (ht : TensorNorm N) (n : ℕ) :
    ∀ d ∈ (N n).support, n ≤ Finsupp.weight weight d := by
  apply support_bound
  intro m hm x
  rw [ht n m x, norm_bound _ _ _ _ _ _ hm]

def lift (x : Fin 6 → K) : Fin 6 → K :=
  ![x 0,x 1,x 0,0,0,0]

theorem TensorNorm.strict {N : ℕ → NormRow K} (ht : TensorNorm N) {n : ℕ} (hn : 0 < n)
    (x : Fin 6 → K) :
    eval (lift x) (weightedHomogeneousComponent weight n (N n)) = 0 := by
  rw [ht n n (lift x)]
  exact norm_strict (x 0) (x 1) hn

variable [IsUltrametricDist K]

theorem repeat_and_scale (h₃ : ‖(3 : K)‖ < 1)
    {W : ℕ → Row K} (hi : IntegralRows W) (hw : TensorWalk W) (hv : FirstVariation W)
    {ρ : K} (hρ : ρ ≠ 0) (hρ' : ‖ρ‖ < 1)
    {x : Fin 6 → K} (hx : ∀ i, ‖x i‖ ≤ ‖ρ‖ ^ weight i)
    {J s Q : K} (hJ : ‖J‖ < 1) (hs : ‖s‖ < 1) (hQ : Q ≠ 0)
    (hm : ∀ n : ℕ, 2 ≤ n →
      (W n).eval₂ (eval x) J = Q * (Pressure.z (2*n) : K) * s^(2*n)) :
    J = 0 ∧ ‖s^2 / ρ‖ ≤ 1 := by
  have he := exact_repetition h₃ hi hw.weights hv (norm_nonneg _) hρ' hx hJ hs hm
  refine ⟨he, scale_bound h₃ hi hw.weights hρ hρ'.le hx hQ ?_⟩
  intro n hn
  have hm' := hm n hn
  rwa [he, decompose, mul_zero, zero_add] at hm'

def NearLift (x : Fin 6 → K) (r : ℝ) : Prop :=
  ‖x 2 - x 0‖ < r ∧ ‖x 3‖ < r^2 ∧ ‖x 4‖ < r ∧ ‖x 5‖ < r

omit [CharZero K] [IsUltrametricDist K] in
theorem NearLift.bounds {x : Fin 6 → K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, ‖x i‖ ≤ r ^ weight i) (hl : NearLift x r) :
    (∀ i, ‖lift x i‖ ≤ r ^ weight i) ∧ (∀ i, ‖x i - lift x i‖ < r ^ weight i) := by
  obtain ⟨hd,he,hg,hi⟩ := hl
  have h0 := hx 0
  have h1 := hx 1
  simp [weight] at h0 h1
  constructor
  · intro i
    fin_cases i <;> simp [lift, weight, h0, h1, hr.le]
  · intro i
    fin_cases i <;> simp [lift, weight, hd, he, hg, hi, hr]

theorem TensorNorm.small {N : ℕ → NormRow K} (ht : TensorNorm N)
    (hi : ∀ n d, ‖(N n).coeff d‖ ≤ 1)
    {ρ : K} (hρ : ρ ≠ 0) (hρ' : ‖ρ‖ < 1)
    {x : Fin 6 → K} (hx : ∀ i, ‖x i‖ ≤ ‖ρ‖ ^ weight i) (hl : NearLift x ‖ρ‖)
    {n : ℕ} (hn : 0 < n) :
    ‖eval x (N n)‖ < ‖ρ‖^n := by
  have hp := norm_pos_iff.mpr hρ
  obtain ⟨hy,hxy⟩ := hl.bounds hp hx
  exact weighted_lift hp hρ' hx hy hxy _ (hi n) (ht.weights n) (ht.strict hn x)

open PowerSeries

omit [CharZero K] [IsUltrametricDist K] in
theorem rescale_deriv (ρ : K) {A V : PowerSeries K}
    (hv : V * A = PowerSeries.X * derivative A) :
    rescale ρ V * rescale ρ A = PowerSeries.X * derivative (rescale ρ A) := by
  rw [← map_mul, hv]
  ext n
  rw [coeff_rescale, Ising3D.coeff_X_mul_derivative,
    Ising3D.coeff_X_mul_derivative, coeff_rescale]
  ring

/-- All input identities use the *unscaled* row variable X. Scaling the norm,
proving its strict smallness and passing to arbitrarily high orders along
the unit pressure ray are part of the conclusion. -/
theorem tensor_strict_scale (h₃ : ‖(3 : K)‖ < 1)
    {N : ℕ → NormRow K} (ht : TensorNorm N) (hi : ∀ n d, ‖(N n).coeff d‖ ≤ 1)
    {ρ : K} (hρ : ρ ≠ 0) (hρ' : ‖ρ‖ < 1)
    {x : Fin 6 → K} (hx : ∀ i, ‖x i‖ ≤ ‖ρ‖ ^ weight i) (hl : NearLift x ‖ρ‖)
    {A V : PowerSeries K} (hA : PowerSeries.constantCoeff A = 1)
    (hN : ∀ n, PowerSeries.coeff n A = eval x (N n))
    (hv : V * A = PowerSeries.X * derivative A)
    {s Q : K} (hQ : Q ≠ 0)
    (hm : ∀ n : ℕ, 2 ≤ n →
      PowerSeries.coeff n V = -3 * (Q * (Pressure.z (2*n) : K) * s^(2*n))) :
    ‖s^2 / ρ‖ < 1 := by
  refine strict_scale h₃ ?_ ?_ (rescale_deriv ρ⁻¹ hv) hQ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,hA]
  · intro n hn
    rw [coeff_rescale,hN,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_lt_iff₀
      (pow_pos (norm_pos_iff.mpr hρ) _),mul_one]
    exact ht.small hi hρ hρ' hx hl hn
  · intro n hn
    rw [coeff_rescale,hm n hn,div_eq_mul_inv,mul_pow,pow_mul]
    ring

end Turns.Repeated
