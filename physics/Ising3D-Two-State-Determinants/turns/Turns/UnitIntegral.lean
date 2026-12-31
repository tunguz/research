import Turns.LogDet
import Turns.Walk

/-!
# Integrality of the exponential of a Laurent constant term

To any finite order a series with constant coefficient one is a product of
factors `1 + r z^p X^k`. Taking the constant term of its logarithmic derivative
keeps precisely the factors with zero displacement. This gives integral
solutions to the exponential recursion to each order. Over a torsion-free
domain the solutions agree on overlaps, giving a single series.
-/

noncomputable section

namespace Turns.Unit

open PowerSeries Walk

variable {R : Type*} [CommRing R]

private def ct (f : (Laurent R)⟦X⟧) : R⟦X⟧ :=
  mk fun k => (coeff k f).coeff 0

private theorem ct_add (f g : (Laurent R)⟦X⟧) : ct (f + g) = ct f + ct g := by
  ext k
  simp [ct]

/-- A Laurent unit together with the existence of its integral scalar unit. -/
private def Good (f : (Laurent R)⟦X⟧) : Prop :=
  constantCoeff f = 1 ∧ ∃ (g : (Laurent R)⟦X⟧) (u : R⟦X⟧),
    d⁄dX f = g * f ∧ constantCoeff u = 1 ∧ d⁄dX u = ct g * u

private theorem good_one : Good (1 : (Laurent R)⟦X⟧) := by
  refine ⟨map_one _, 0, 1, by simp, map_one _, ?_⟩
  ext n
  simp [ct]

private theorem Good.mul {f g : (Laurent R)⟦X⟧} (hf : Good f) (hg : Good g) :
    Good (f * g) := by
  obtain ⟨hf, a, u, hfa, hu, hau⟩ := hf
  obtain ⟨hg, b, v, hgb, hv, hbv⟩ := hg
  refine ⟨by simp [hf, hg], a + b, u * v, ?_, by simp [hu, hv], ?_⟩
  · rw [Derivation.leibniz, hfa, hgb, smul_eq_mul, smul_eq_mul, add_mul, add_comm]
    congr 1 <;> ac_rfl
  · rw [Derivation.leibniz, hau, hbv, smul_eq_mul, smul_eq_mul, ct_add, add_mul, add_comm]
    congr 1 <;> ac_rfl

private def factor (r : R) (k : ℕ) : R⟦X⟧ := 1 + C r * X ^ (k + 1)

@[simp] private theorem factor_constant (r : R) (k : ℕ) : constantCoeff (factor r k) = 1 := by
  simp [factor]

private theorem coeff_mul_factor (g : R⟦X⟧) (r : R) (k n : ℕ) :
    coeff n (g * factor r k) = coeff n g +
      if k + 1 ≤ n then coeff (n - (k + 1)) g * r else 0 := by
  rw [factor, mul_add, mul_one, ← mul_assoc, map_add, coeff_mul_X_pow', coeff_mul_C]

private theorem coeff_deriv_factor (r : R) (k n : ℕ) :
    coeff n (d⁄dX (factor r k)) = (if n = k then r else 0) * (↑(n + 1 : ℕ) : R) := by
  rw [coeff_derivative, factor, map_add, coeff_C_mul_X_pow, coeff_one]
  simp

private theorem off_origin (p : Site) (hp : p ≠ 0) (m : ℕ) : p ≠ -(m • p) := by
  intro h
  apply hp
  have he : (m + 1) • p = 0 := by rw [succ_nsmul, add_comm, ← eq_neg_iff_add_eq_zero]; exact h
  funext t
  have ht := congrFun he t
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, mul_eq_zero] at ht
  exact ht.resolve_left (by omega)

private theorem good_factor (p : Site) (r : R) (k : ℕ) :
    Good (factor (AddMonoidAlgebra.single p r) k) := by
  let f := factor (AddMonoidAlgebra.single p r) k
  let g := d⁄dX f * f.invOfUnit 1
  have hf : d⁄dX f = g * f := by
    unfold g
    rw [mul_assoc, invOfUnit_mul _ 1 (factor_constant _ _), mul_one]
  refine ⟨factor_constant _ _, g, ?_⟩
  have he (n : ℕ) (s : Site) :
      (if n = k then (AddMonoidAlgebra.single p r : Laurent R) else 0).coeff s *
        (↑(n + 1 : ℕ) : R) =
      (coeff n g).coeff s + if k + 1 ≤ n then
        (coeff (n - (k + 1)) g).coeff (s + -p) * r else 0 := by
    have h := congrArg (coeff n) hf
    unfold f at h
    rw [coeff_mul_factor, coeff_deriv_factor] at h
    have ht := congrArg (fun a : Laurent R => a.coeff s) h
    simp only [AddMonoidAlgebra.coeff_mul_natCast, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply] at ht
    rw [ht]
    split <;> simp
  by_cases hp : p = 0
  · refine ⟨factor r k, hf, factor_constant _ _, ?_⟩
    ext n
    rw [coeff_deriv_factor, coeff_mul_factor, ct, coeff_mk, coeff_mk]
    have h := he n 0
    subst p
    split_ifs at h ⊢ <;> simpa using h
  · have hz (n m : ℕ) : (coeff n g).coeff (-(m • p)) = 0 := by
      induction n using Nat.strong_induction_on generalizing m with
      | ind n ih =>
        have h := he n (-(m • p))
        have h0 : (if n = k then (AddMonoidAlgebra.single p r : Laurent R) else 0).coeff
            (-(m • p)) = 0 := by
          split
          · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (off_origin p hp m)]
          · simp
        rw [h0, zero_mul] at h
        split at h
        · rw [show -(m • p) + -p = -((m + 1) • p) by rw [succ_nsmul, neg_add],
            ih (n - (k + 1)) (by omega), zero_mul, add_zero] at h
          exact h.symm
        · exact (h.trans (add_zero _)).symm
    refine ⟨1, hf, map_one _, ?_⟩
    ext n
    simpa [ct] using (hz n 0).symm

/-- Correct a single Laurent coefficient without changing earlier coefficients. -/
private theorem correction {f : (Laurent R)⟦X⟧} (hf : Good f) (a : Laurent R) (k : ℕ) :
    ∃ g, Good g ∧ coeff (k + 1) g = coeff (k + 1) f + a ∧
      ∀ n ≤ k, coeff n g = coeff n f := by
  induction a using AddMonoidAlgebra.induction with
  | zero => exact ⟨f, hf, by simp, fun _ _ => rfl⟩
  | single_add p r a _ _ ih =>
    obtain ⟨g, hg, ha, he⟩ := ih
    refine ⟨_, hg.mul (good_factor p r k), ?_, ?_⟩
    · rw [coeff_mul_factor, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
        hg.1, one_mul, ha, add_assoc, add_comm a]
    · intro n hn
      rw [coeff_mul_factor, ite_eq_right (by omega), add_zero, he n hn]

private theorem approximate {f : (Laurent R)⟦X⟧} (hf : constantCoeff f = 1) (k : ℕ) :
    ∃ g, Good g ∧ ∀ n ≤ k, coeff n g = coeff n f := by
  induction k with
  | zero =>
    refine ⟨1, good_one, fun n hn => ?_⟩
    simp [Nat.eq_zero_of_le_zero hn, hf]
  | succ k ih =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨g', hg', ha, he'⟩ := correction hg (coeff (k+1) f - coeff (k+1) g) k
    refine ⟨g', hg', fun n hn => ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · rw [ha, add_comm, sub_add_cancel]
    · rw [he' n (by omega), he n (by omega)]

private theorem coeff_product (g f : R⟦X⟧) (n : ℕ) :
    coeff n (g * f) = ∑ k ∈ Finset.range (n + 1), coeff k g * coeff (n - k) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k j => coeff k g * coeff j f)]

private theorem log_agree {f g a b : R⟦X⟧} {N : ℕ} (hf : constantCoeff f = 1)
    (ha : d⁄dX f = a * f) (hb : d⁄dX g = b * g)
    (he : ∀ n ≤ N, coeff n g = coeff n f) :
    ∀ n < N, coeff n b = coeff n a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have h : coeff n (b * g) = coeff n (a * f) := by
      rw [← hb, ← ha, coeff_derivative, coeff_derivative, he (n+1) hn]
    have hpre : ∑ k ∈ Finset.range n, coeff k b * coeff (n - k) g =
        ∑ k ∈ Finset.range n, coeff k a * coeff (n - k) f := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [ih k hk' (by omega), he (n-k) (by omega)]
    rw [coeff_product, coeff_product, Finset.sum_range_succ,
      Finset.sum_range_succ, hpre, Nat.sub_self, he 0 (Nat.zero_le _),
      coeff_zero_eq_constantCoeff_apply, hf, mul_one, mul_one] at h
    exact add_left_cancel h

private def Solution (d u : ℕ → R) (N : ℕ) : Prop :=
  u 0 = 1 ∧ ∀ n < N, (↑(n+1 : ℕ) : R) * u (n+1) =
    ∑ k ∈ Finset.range (n+1), d k * u (n-k)

private theorem finite_solution {f a : (Laurent R)⟦X⟧} (hf : constantCoeff f = 1)
    (ha : d⁄dX f = a * f) (N : ℕ) :
    ∃ u, Solution (fun k => (coeff k a).coeff 0) u N := by
  obtain ⟨g, ⟨_, b, u, hb, hu, hu'⟩, he⟩ := approximate hf N
  refine ⟨fun n => coeff n u, by simpa using hu, fun n hn => ?_⟩
  rw [mul_comm, Nat.cast_succ, ← coeff_derivative, hu', coeff_product]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Finset.mem_range.mp hk
  rw [ct, coeff_mk, log_agree hf ha hb he k (by omega)]

variable [IsDomain R] [CharZero R]

private theorem solution_agree {d u v : ℕ → R} {N M : ℕ}
    (hu : Solution d u N) (hv : Solution d v M) :
    ∀ n ≤ N, n ≤ M → u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hm
    cases n with
    | zero => rw [hu.1, hv.1]
    | succ n =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : (↑(n+1 : ℕ) : R) ≠ 0)
      rw [hu.2 n hn, hv.2 n hm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih (n-k) (by omega) (by omega) (by omega)]

/-- The scalar unit whose logarithmic derivative records exactly the closed walks.
This construction requires neither a rational coefficient ring nor a division
operation in the ring of coefficients. -/
theorem exists_unit (A : Blocks R) :
    ∃ u : ℕ → R, u 0 = 1 ∧ ∀ n : ℕ, (↑(n+1 : ℕ) : R) * u (n+1) =
      ∑ k ∈ Finset.range (n+1), -moment A (k+1) * u (n-k) := by
  have h (N : ℕ) : ∃ u, Solution (fun k => -moment A (k+1)) u N := by
    simpa only [coeff_mk, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, moment] using
      finite_solution (LogDet.constantCoeff_detSeries (symbol A))
        (LogDet.derivative_detSeries (symbol A)) N
  choose v hv using h
  refine ⟨fun n => v n n, (hv 0).1, fun n => ?_⟩
  rw [(hv (n+1)).2 n (by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [solution_agree (hv (n+1)) (hv (n-k)) (n-k) (by omega) le_rfl]

/-- Integrate a projected logarithmic derivative for any unit Laurent series. -/
theorem exists_projected (f a : (Laurent R)⟦X⟧) (hf : constantCoeff f = 1)
    (ha : d⁄dX f = a * f) :
    ∃ u : ℕ → R, u 0 = 1 ∧ ∀ n : ℕ, (↑(n+1 : ℕ) : R) * u (n+1) =
      ∑ k ∈ Finset.range (n+1), (coeff k a).coeff 0 * u (n-k) := by
  choose v hv using finite_solution hf ha
  refine ⟨fun n => v n n, (hv 0).1, fun n => ?_⟩
  rw [(hv (n+1)).2 n (by omega)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [solution_agree (hv (n+1)) (hv (n-k)) (n-k) (by omega) le_rfl]

end Turns.Unit
