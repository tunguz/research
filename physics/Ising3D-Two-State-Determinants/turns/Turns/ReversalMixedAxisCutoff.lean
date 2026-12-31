import Turns.ReversalMixedAxisPrincipal

/-!
# Removing the independent degree marker

At each perturbation order n, truncating the ordinary logarithm by the
number of powers of one minus the normalized tensor gives the same result
as truncating by total degree in the two amplitudes. This comparison is
prior to any cancellation between powers.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries Finset
open AddMonoidAlgebra (single single_pow single_mul_single)
variable {R : Type*} [CommRing R]
abbrev LP (R : Type*) [CommRing R] := LaurentPolynomial R⟦X⟧

def atOrder (n : ℕ) : LP R →+ R where
  toFun x := coeff n (project x)
  map_zero' := by simp [project]
  map_add' f g := by rw [project_add,map_add]

def plain (d g : R⟦X⟧) : LP R :=
  (1-single 1 d)*(1-single (-1) g)

lemma shift_sum (N : ℕ) (h : LP R →+ R) (p : (LP R)⟦X⟧) :
    ∑ m ∈ range N, h (coeff m (p*X)) = ∑ m ∈ range (N-1), h (coeff m p) := by
  cases N with
  | zero => simp
  | succ N => rw [sum_range_succ']; simp [coeff_succ_mul_X]

def mulOrder (n : ℕ) (a : LP R) : LP R →+ R :=
  (atOrder n).comp (AddMonoidHom.mulLeft a)

lemma shifted (n N : ℕ) (a b : LP R) (p : (LP R)⟦X⟧) :
    ∑ m ∈ range N, atOrder n (a * coeff m (C b*p*X)) =
      ∑ m ∈ range (N-1), atOrder n (a*b * coeff m p) := by
  have h := shift_sum N (mulOrder n a) (C b * p)
  change (∑ m ∈ range N, atOrder n (a * coeff m (C b * p * X))) =
      (∑ m ∈ range (N-1), atOrder n (a * coeff m (C b * p))) at h
  simpa only [coeff_C_mul, mul_assoc] using h

lemma shifted₂ (n N : ℕ) (a b c : LP R) (p : (LP R)⟦X⟧) :
    ∑ m ∈ range N, atOrder n (a * coeff m (C (b*c)*p*X*X)) =
      ∑ m ∈ range (N-1-1), atOrder n (a*b*c * coeff m p) := by
  have h := shift_sum N (mulOrder n a) (C (b*c) * p * X)
  change (∑ m ∈ range N, atOrder n (a * coeff m (C (b*c) * p * X * X))) =
      (∑ m ∈ range (N-1), atOrder n (a * coeff m (C (b*c) * p * X))) at h
  rw [h, shifted, mul_assoc a b c]

lemma compare_power (d g c : R⟦X⟧) (hg : constantCoeff g = 0) (n k a b N : ℕ)
    (hb : 2*n ≤ a+b+N) :
    let v : LP R := single 1 d
    let u : LP R := single (-1) g
    let A := single 0 c * v^a * u^b
    atOrder n (A*(1-plain d g)^k) =
      ∑ m ∈ range N, atOrder n (A*coeff m ((1-marked d g)^k)) := by
  let v : LP R := single 1 d
  let u : LP R := single (-1) g
  let W := fun i j : ℕ => single 0 c * v^i * u^j
  change atOrder n (W a b*(1-plain d g)^k) =
      ∑ m ∈ range N, atOrder n (W a b*coeff m ((1-marked d g)^k))
  induction k generalizing a b N with
  | zero =>
    rw [pow_zero,pow_zero,mul_one]
    cases N with
    | zero =>
      rw [sum_range_zero]
      change coeff n (project (single 0 c * single (1:ℤ) d^a * single (-1:ℤ) g^b)) = 0
      rw [single_pow,single_pow,single_mul_single,single_mul_single,zero_add,
        nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_neg_one,← sub_eq_add_neg]
      exact mixed_bound d g c hg a b n hb
    | succ N =>
      rw [sum_eq_single_of_mem 0 (by simp),coeff_zero_one,mul_one]
      intro m _ hm
      rw [coeff_one,ite_eq_right hm,mul_zero,map_zero]
  | succ k ih =>
    have h₁ : 1-plain d g = v+u-v*u := by unfold plain v u; ring
    have h₂ : (1-marked d g)^(k+1) =
        C v*(1-marked d g)^k*X + C u*(1-marked d g)^k*X -
        C (v*u)*(1-marked d g)^k*X*X := by
      rw [pow_succ',map_mul]
      unfold marked v u
      ring
    have hv : W a b * v = W (a+1) b := by unfold W; ring
    have hu : W a b * u = W a (b+1) := by unfold W; ring
    have hvu : W (a+1) b * u = W (a+1) (b+1) := by unfold W; ring
    rw [pow_succ',h₂]
    simp only [map_sub,map_add,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [shifted, shifted, shifted₂, h₁, ← mul_assoc, mul_sub, mul_add, ← mul_assoc,
      hv,hu,hvu,← h₁,sub_mul,add_mul,map_sub,map_add,ih (a+1) b (N-1) (by omega),
      ih a (b+1) (N-1) (by omega),ih (a+1) (b+1) (N-1-1) (by omega)]


variable [Algebra ℚ R]

theorem ordinary_log (d g : R⟦X⟧) (hg : constantCoeff g = 0) (n N : ℕ) (hn : 2*n ≤ N) :
    atOrder n (∑ k ∈ range (N+1),
      algebraMap ℚ (LP R) (-1/(k:ℚ)) * (1-plain d g)^k) = coeff n (-logOf (1-g)) := by
  have he := project_log (RingHom.id R) d g hg n N (by omega)
  rw [PowerSeries.map_id, RingHom.id_apply,id_eq] at he
  rw [← he,map_sum]
  have ht (k : ℕ) :
      atOrder n (algebraMap ℚ (LP R) (-1/(k:ℚ))*(1-plain d g)^k) =
      ∑ m ∈ range (N+1), atOrder n (algebraMap ℚ (LP R) (-1/(k:ℚ))*
        coeff m ((1-marked d g)^k)) := by
    have hc := compare_power d g (algebraMap ℚ R⟦X⟧ (-1/(k:ℚ))) hg n k 0 0 (N+1) (by omega)
    simp only [pow_zero,mul_one] at hc
    exact hc
  simp_rw [ht]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have h0 : constantCoeff (1-marked d g) = 0 := by simp [marked]
  have h := Turns.Axis.coeff_log_complement _ h0 m
  rw [sub_sub_cancel] at h
  change _ = atOrder n (coeff m (logOf (marked d g)))
  rw [h,map_sum]
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right (by simpa using hm : m ≤ N) 1))
  intro k _ hk
  have hv : coeff m ((1-marked d g)^k) = 0 := X_pow_dvd_iff.mp
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) k) m (by simp only [mem_range] at hk; omega)
  rw [hv,mul_zero,map_zero]

end Turns.ReversalMixed.Axis
