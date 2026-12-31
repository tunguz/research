import Turns.ReversalStraightLimitScale
import Turns.ReversalStraightLimitRows
import Turns.EulerCyclic

/-!
# Strictness at the straight boundary from a lifted rational identity

The equality case uses the denominator bound at degree four. In the
strict case we avoid any estimates for binomial powers by integrating
after clearing denominators. A power of the norm reduces to one. The
first nonconstant degree implies the reduced norm itself is one.
-/
noncomputable section
namespace Turns.Reversal.Straight.Boundary
open PowerSeries

variable {A K : Type*} [CommRing A] [IsDomain A] [CharZero A] [Field K] [CharP K 3]

/-- The signs correspond to the two possible signs of the rational exponent. -/
def Comparison (g : A) (V : A⟦X⟧) (a b : ℕ) : Prop :=
  (a : A⟦X⟧) * Euler.scaledV g = (b : A⟦X⟧) * V ∨
    (a : A⟦X⟧) * Euler.scaledV g + (b : A⟦X⟧) * V = 0

variable {g : A} {V S : A⟦X⟧} {a b : ℕ} {δ : ℕ → A}

/-- The original lifted match, with variable in bonds, implies the
normalized equations after division by six. -/
theorem Comparison.normalized (h : Comparison g V a b)
    (hδ : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → coeff (2*n) V = 6 * δ n) :
    ∃ q : ℤ, q.natAbs = a ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 6 →
      (b : A) * δ n = 2 * q * (Pressure.z (2*n) : A) * g^(2*n) := by
  have hn (n : ℕ) : coeff (2*n) ((a : A⟦X⟧) * Euler.scaledV g) =
      6 * (2 * a * (Pressure.z (2*n) : A) * g^(2*n)) := by
    rw [coeff_natCast_mul, Euler.scaledV, coeff_rescale, coeff_map, coeff_mk,
      Int.coe_castRingHom, Pressure.V]
    simp only [Int.cast_mul, Int.cast_ofNat]
    ring
  rcases h with h|h
  · refine ⟨a, by simp, ?_⟩
    intro n hl hu
    have he := hn n
    rw [h,coeff_natCast_mul,hδ _ hl hu, mul_left_comm] at he
    rw [Int.cast_natCast]
    exact mul_left_cancel₀ (by norm_num : (6 : A) ≠ 0) he
  · refine ⟨-(a : ℤ), by simp, ?_⟩
    intro n hl hu
    have he := hn n
    rw [eq_neg_of_add_eq_zero_left h, map_neg, coeff_natCast_mul, hδ _ hl hu] at he
    rw [Int.cast_neg, Int.cast_natCast]
    apply mul_left_cancel₀ (by norm_num : (6 : A) ≠ 0)
    linear_combination -he

omit [CharP K 3] in
/-- Integration and reduction are done in this order. -/
theorem Comparison.reduce (φ : A →+* K) (h : Comparison g V a b)
    (hS : constantCoeff S = 1) (hv : V * S = X * derivative S) :
    Euler.scaledUnit (φ g) ^ a = PowerSeries.map φ S ^ b ∨
    Euler.scaledUnit (φ g) ^ a * PowerSeries.map φ S ^ b = 1 := by
  have he := Euler.powers_of_logDerivative (Euler.scaledUnit_derivative g) hv
    (Euler.scaledUnit_one g) hS h
  rcases he with he|he
  · exact Or.inl (by simpa only [map_pow,Euler.map_scaledUnit] using! congrArg (PowerSeries.map φ) he)
  · exact Or.inr (by simpa only [map_mul,map_pow,map_one,Euler.map_scaledUnit] using! congrArg (PowerSeries.map φ) he)

private theorem torsion_free {N : K⟦X⟧} (hN : constantCoeff N = 1)
    (hb : b ≠ 0) (h : N ^ b = 1) : N = 1 := by
  by_contra he
  have hne : (N - 1).order ≠ ⊤ := fun e => he (sub_eq_zero.mp (order_eq_top.mp e))
  obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp hne
  have ho := Euler.order_pow_sub_one 3 hN hb
  rw [h,sub_self,order_zero,← hj,nsmul_eq_mul] at ho
  exact (ENat.natCast_ne_top (3 ^ b.factorization 3 * j)) (by simpa using ho.symm)

/-- No estimate involving factorials is required. The denominator b need
not be a unit. -/
theorem Comparison.below (φ : A →+* K) (h : Comparison g V a b)
    (hS : constantCoeff S = 1) (hv : V * S = X * derivative S)
    (hb : b ≠ 0) (hg : φ g = 0) :
    PowerSeries.map φ S = 1 := by
  have hc : constantCoeff (PowerSeries.map φ S) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hS, map_one]
  apply torsion_free hc hb
  have hr := h.reduce φ hS hv
  have ht : Euler.scaledUnit (φ g) = 1 := by
    rw [hg, Euler.scaledUnit, rescale_zero, RingHom.comp_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      Euler.pressureUnit_spec.1,map_one,map_one]
  rw [ht, one_pow, one_mul] at hr
  exact hr.elim Eq.symm id

omit [IsDomain A] [CharZero A] in
/-- At scale equality the degree-four row implies 3 does not divide the
denominator, even if the numerator is a multiple of three. -/
private theorem denominator (φ : A →+* K) {q : ℤ} (hq : q.natAbs = a)
    (hcop : a.Coprime b) {d : A} (h : (b : A) * d = 2 * q) :
    (b : K) ≠ 0 := by
  intro he
  have hq0 : (q : K) = 0 := by
    have hh := congrArg φ h
    rw [map_mul, map_mul, map_ofNat, map_natCast, map_intCast, he, zero_mul] at hh
    have h2 : (2 : K) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide)
    exact (mul_eq_zero.mp hh.symm).resolve_left h2
  have hq' := (hcop.cast (R := K)).ne_zero_or_ne_zero.resolve_right (not_not.mpr he)
  rcases Int.natAbs_eq_iff.mp hq with heq|heq <;>
    simp [heq,hq'] at hq0

/-- Reduction of the derivative rows at both scales. At a strict scale,
cancel the characteristic-zero denominator against the degree-four row
before reducing. -/
theorem Comparison.targets (φ : A →+* K) (h : Comparison g V a b)
    (hδ : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → coeff (2*n) V = 6 * δ n)
    (hb : b ≠ 0) (hcop : a.Coprime b) (hg : φ g = 0 ∨ g = 1) :
    ∃ s : K, s^3 = s ∧ (g ≠ 1 → s = 0) ∧ (g = 1 → ¬3 ∣ b) ∧
      ∀ n : ℕ, 2 ≤ n → n ≤ 6 → (n ≠ 2 ∨ g = 1) →
      φ (δ n) = 2 * s * (Pressure.z (2*n) : K) := by
  obtain ⟨q,hq,hr⟩ := h.normalized hδ
  have hd := hr 2 le_rfl (by decide)
  rw [show Pressure.z (2*2) = 1 from Euler.z_table_le_twelve 4 (by decide),
    Int.cast_one,mul_one] at hd
  rcases hg with hg|hg
  · have hn : g ≠ 1 := fun e => one_ne_zero (by rw [e,map_one] at hg; exact hg)
    refine ⟨0, by simp, fun _ => rfl, fun e => (hn e).elim, ?_⟩
    intro n hl hu hne
    have hl' := hne.resolve_right hn
    have hfac : δ n = δ 2 * (Pressure.z (2*n) : A) * g^(2*n-4) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb : (b : A) ≠ 0)
      rw [hr _ hl hu, ← mul_assoc, ← mul_assoc, hd]
      rw [show g ^ (2*n) = g ^ (2*2) * g ^ (2*n-4) by
        rw [← pow_add, show 2*2+(2*n-4) = 2*n by omega]]
      ring
    rw [hfac,map_mul,map_pow,hg,zero_pow (by omega),mul_zero,mul_zero,zero_mul]
  · subst g
    rw [one_pow,mul_one] at hd
    have hbk := denominator φ hq hcop hd
    refine ⟨(q : K)/b, ?_, fun e => (e rfl).elim,
      fun _ => (CharP.cast_eq_zero_iff K 3 b).not.mp hbk, ?_⟩
    · rw [← frobenius_def]
      simp only [map_div₀,map_intCast,map_natCast]
    · intro n hl hu _
      have he := congrArg φ (hr n hl hu)
      simp only [map_mul,map_intCast,map_natCast,map_ofNat,one_pow,mul_one] at he
      apply mul_left_cancel₀ hbk
      rw [he]
      field_simp

/-- The five small derivative rows and two factorizations used at
the limiting boundary suffice for strictness. `δ` denotes the actual
divided derivative coefficient, and `δ'` its polynomial computation
on convenient lifts having the same residues. The change of lift
is made only after division. The scale is `g^2 = y/χ`. -/
theorem strict_from_lift (φ : A →+* K) {R D C : A} {e : K} {δ' : ℕ → A}
    (he : e = φ D) (hne : φ R ≠ 0 ∨ φ D ≠ 0 ∨ e ≠ 0 ∨ φ C ≠ 0)
    (h : Comparison g V a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) (hg : φ g = 0 ∨ g = 1)
    (hS : constantCoeff S = 1) (hv : V * S = X * derivative S)
    (hδ : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → coeff (2*n) V = 6 * δ n)
    (hcongr : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → φ (δ' n) = φ (δ n))
    (hδ' : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → 6 * δ' n = sixDerivative R D C n)
    (hN : φ C = 0 → φ R = 0 → let u := PowerSeries.C (φ D) * X ^ 2
      PowerSeries.map φ S * ((1 + u)^2)^6 = (1+u)^3 * (1-u^2)^6 * ((1-u)*(1+u))^12)
    (hOne : φ C = 0 → φ D = 0 → PowerSeries.map φ S = 1) :
    φ g = 0 ∧ φ D = 0 ∧ e = 0 ∧ φ C = 0 ∧ φ R ≠ 0 := by
  obtain ⟨s,hs,hstrict,hd,ht⟩ := h.targets φ hδ hb hcop hg
  have ht' (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 6) (hn : n ≠ 2 ∨ g = 1) :
      φ (δ' n) = 2 * s * (Pressure.z (2*n) : K) :=
    (hcongr _ hl hu).trans (ht _ hl hu hn)
  have hbelow (hn : g ≠ 1) : PowerSeries.map φ S = 1 :=
    h.below φ hS hv hb (hg.resolve_right hn)
  have hEq (hu : g = 1) : Target (PowerSeries.map φ S) := by
    refine ⟨a,b,ha,hd hu,?_⟩
    have hr := h.reduce φ hS hv
    rw [hu,map_one, Euler.scaledUnit,rescale_one] at hr
    exact hr
  have hh := strict_of_coefficients φ he hne hs hstrict hδ' ht'
    (fun hC hR => product_model _ _ (hN hC hR)) hOne hbelow hEq
  exact ⟨hg.resolve_right hh.1, hh.2⟩

end Turns.Reversal.Straight.Boundary
