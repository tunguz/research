import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Decay of Taylor coefficients and principal parts

The fixed-precision arguments in §§4–5 of `research/directional_turns/cyclic.md`
work over any commutative ring, including quotients by powers of a maximal ideal.
In §4 the leading coefficient of the denominator is a unit. In §5 the
Laurent variable is τ = 1 − X and only the negative powers must vanish.
-/

noncomputable section

namespace Turns.Decay

open scoped Polynomial PowerSeries LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- At a single precision, decay means that the Taylor coefficients eventually vanish. -/
def FiniteTail (f : R⟦X⟧) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, PowerSeries.coeff n f = 0

theorem FiniteTail.polynomial {f : R⟦X⟧} (hf : FiniteTail f) :
    ∃ p : R[X], f = ↑p := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨PowerSeries.trunc N f, PowerSeries.ext fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split
  · rfl
  · exact hN n (by omega)

/-- The fixed-precision argument at infinity. The leading term of the denominator
survives multiplication by every nonzero coefficient, even a nilpotent one. -/
theorem constant_of_finiteTail {f : R⟦X⟧} {p q : R[X]} (hf : FiniteTail f)
    (he : f * ↑q = ↑p) (hdeg : p.natDegree ≤ q.natDegree)
    (hu : IsUnit q.leadingCoeff) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  obtain ⟨g, rfl⟩ := hf.polynomial
  rw [← Polynomial.coe_mul, Polynomial.coe_inj] at he
  subst p
  by_cases hg : g = 0
  · simp [hg]
  have hn : g.leadingCoeff * q.leadingCoeff ≠ 0 :=
    mt hu.mul_left_eq_zero.mp (Polynomial.leadingCoeff_ne_zero.mpr hg)
  rw [Polynomial.natDegree_mul' hn] at hdeg
  rw [Polynomial.constantCoeff_coe, ← Polynomial.coe_C, Polynomial.coe_inj]
  exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)

/-- An expansion bounded at infinity with denominator of unit leading coefficient.
We only use the identity after clearing the denominator. -/
def BoundedAtInfinity (f : R⟦X⟧) : Prop :=
  ∃ p q : R[X], f * ↑q = ↑p ∧ p.natDegree ≤ q.natDegree ∧ IsUnit q.leadingCoeff

namespace BoundedAtInfinity

variable {f g : R⟦X⟧}

theorem zero : BoundedAtInfinity (0 : R⟦X⟧) :=
  ⟨0, 1, by simp, by simp, by simp⟩

private theorem of_subsingleton [Subsingleton R] : BoundedAtInfinity f := by
  rw [Subsingleton.elim f 0]
  exact zero

theorem add (hf : BoundedAtInfinity f) (hg : BoundedAtInfinity g) :
    BoundedAtInfinity (f + g) := by
  cases subsingleton_or_nontrivial R
  · exact of_subsingleton
  obtain ⟨p, q, he, hd, hu⟩ := hf
  obtain ⟨r, s, he', hd', hu'⟩ := hg
  have hn := (hu.mul hu').ne_zero
  refine ⟨p * s + q * r, q * s, ?_, ?_, ?_⟩
  · rw [Polynomial.coe_mul, add_mul, ← mul_assoc, he, mul_left_comm g, he',
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul]
  · rw [Polynomial.natDegree_mul' hn]
    exact Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right hd _))
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left hd' _))
  · rw [Polynomial.leadingCoeff_mul' hn]
    exact hu.mul hu'

theorem mul (hf : BoundedAtInfinity f) (hg : BoundedAtInfinity g) :
    BoundedAtInfinity (f * g) := by
  cases subsingleton_or_nontrivial R
  · exact of_subsingleton
  obtain ⟨p, q, he, hd, hu⟩ := hf
  obtain ⟨r, s, he', hd', hu'⟩ := hg
  have hn := (hu.mul hu').ne_zero
  refine ⟨p * r, q * s, ?_, ?_, ?_⟩
  · rw [Polynomial.coe_mul, mul_mul_mul_comm, he, he', Polynomial.coe_mul]
  · rw [Polynomial.natDegree_mul' hn]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd hd')
  · rw [Polynomial.leadingCoeff_mul' hn]
    exact hu.mul hu'

theorem map (hf : BoundedAtInfinity f) (φ : R →+* S) :
    BoundedAtInfinity (PowerSeries.map φ f) := by
  cases subsingleton_or_nontrivial S
  · exact of_subsingleton
  obtain ⟨p, q, he, hd, hu⟩ := hf
  refine ⟨p.map φ, q.map φ, ?_, ?_, ?_⟩
  · rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, he]
  · rw [Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff φ hu]
    exact Polynomial.natDegree_map_le.trans hd
  · rw [Polynomial.leadingCoeff_map_eq_of_isUnit_leadingCoeff φ hu]
    exact hu.map φ

/-- Partial fractions may introduce nonintegral coefficients. Once the denominator
is integral, the Taylor coefficients recover the numerator over the smaller ring. -/
theorem of_extension {φ : R →+* S} (hφ : Function.Injective φ)
    {p : S[X]} {q : R[X]} (he : PowerSeries.map φ f * ↑(q.map φ) = ↑p)
    (hd : p.natDegree ≤ q.natDegree) (hu : IsUnit q.leadingCoeff) :
    BoundedAtInfinity f := by
  rw [Polynomial.polynomial_map_coe, ← map_mul] at he
  have hzero : ∀ n > q.natDegree, PowerSeries.coeff n (f * (q : R⟦X⟧)) = 0 := by
    intro n hn
    apply hφ
    rw [← PowerSeries.coeff_map, he, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn), map_zero]
  refine ⟨PowerSeries.trunc (q.natDegree + 1) (f * (q : R⟦X⟧)), q, ?_, ?_, hu⟩
  · refine PowerSeries.ext fun n ↦ ?_
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split
    · rfl
    · exact hzero n (by omega)
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)

end BoundedAtInfinity

/-- The unit 1 − X in the formal power series ring. -/
def tauUnit (R : Type*) [CommRing R] : R⟦X⟧ˣ :=
  (show IsUnit (1 - PowerSeries.X : R⟦X⟧) by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp).unit

/-- Taylor expansion at X = 0 of a Laurent polynomial in τ = 1 − X. -/
def expand : R[T;T⁻¹] →+* R⟦X⟧ :=
  LaurentPolynomial.eval₂ PowerSeries.C (tauUnit R)

@[simp] theorem expand_toLaurent (p : R[X]) :
    expand p.toLaurent = ↑(p.comp (1 - Polynomial.X)) := by
  rw [expand, LaurentPolynomial.eval₂_toLaurent,
    ← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_comp, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X]
  rfl

theorem reflect_twice (p : R[X]) :
    (p.comp (1 - Polynomial.X)).comp (1 - Polynomial.X) = p := by
  rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp, sub_sub_cancel, Polynomial.comp_X]

/-- Clear a power of τ, then use the involution X ↦ 1 − X on ordinary polynomials. -/
theorem expand_injective : Function.Injective (expand (R := R)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨d, p, hp⟩ := f.exists_T_pow
  have h : expand p.toLaurent = 0 := by rw [hp, map_mul, hf, zero_mul]
  rw [expand_toLaurent, Polynomial.coe_eq_zero_iff] at h
  have hp0 : p = 0 := by rw [← reflect_twice p, h, Polynomial.zero_comp]
  rw [hp0, map_zero] at hp
  exact (LaurentPolynomial.isUnit_T _).mul_left_eq_zero.mp hp.symm

/-- No principal part can have a polynomial Taylor expansion. -/
theorem principal_eq_zero_of_finiteTail {f : R[T;T⁻¹]} (hf : FiniteTail (expand f))
    {k : ℤ} (hk : k < 0) : f.coeff k = 0 := by
  obtain ⟨p, hp⟩ := hf.polynomial
  have he : f = (p.comp (1 - Polynomial.X)).toLaurent := by
    apply expand_injective
    rw [hp, expand_toLaurent, reflect_twice]
  rw [he, ← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
  rintro h
  obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp h
  exact hk.not_ge (Int.natCast_nonneg n)

/-- The whole expansion commutes with every coefficient map, including
reduction modulo an ideal. No bound on the pole order enters the statement. -/
theorem expand_map (g : R →+* S) (f : R[T;T⁻¹]) :
    expand (AddMonoidAlgebra.mapRingHom ℤ g f) = PowerSeries.map g (expand f) := by
  have mono (n : ℕ) (r : R) :
      expand (AddMonoidAlgebra.mapRingHom ℤ g (LaurentPolynomial.C r * LaurentPolynomial.T n)) =
        PowerSeries.map g (expand (LaurentPolynomial.C r * LaurentPolynomial.T n)) := by
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T,
      expand, expand, LaurentPolynomial.eval₂_C_mul_T_n, LaurentPolynomial.eval₂_C_mul_T_n]
    simp [tauUnit]
  refine LaurentPolynomial.reduce_to_polynomial_of_mul_T f
    (Q := fun p ↦ expand (AddMonoidAlgebra.mapRingHom ℤ g p) =
      PowerSeries.map g (expand p)) ?_ ?_
  · intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add, map_add]
    | monomial n r => rw [Polynomial.toLaurent_C_mul_T]; exact mono n r
  · intro p hp
    have ht : expand (AddMonoidAlgebra.mapRingHom ℤ g (LaurentPolynomial.T 1)) =
        PowerSeries.map g (expand (LaurentPolynomial.T 1)) := by simpa using mono 1 1
    rw [map_mul, map_mul, map_mul, map_mul, ht] at hp
    exact ((LaurentPolynomial.isUnit_T _).map expand |>.map (PowerSeries.map g)).mul_right_cancel hp

/-- Coefficients tend to zero for the I-adic filtration. -/
def Decays (I : Ideal R) (f : R⟦X⟧) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, PowerSeries.coeff n f ∈ I ^ d

variable {I : Ideal R}

private theorem quadratic_le_pow_three (k : ℕ) : k * (k + 1) ≤ 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; decide
    rw [Nat.pow_succ]
    calc
      _ ≤ (k + 1) * (k * 3) := Nat.mul_le_mul_left _ (by omega)
      _ = k * (k + 1) * 3 := by rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) k]
      _ ≤ _ := Nat.mul_le_mul_right 3 ih

/-- In uniformizer units, a denominator 3r with 1 ≤ r ≤ n loses at most
e(1 + ⌊log₃ n⌋) powers, where e is the ramification index. The linear gain
from n small parameters eventually exceeds this loss by any precision d. -/
theorem log_cutoff (e d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, d + e * (1 + Nat.log 3 n) ≤ n := by
  refine ⟨3 ^ (d + e), fun n hn ↦ ?_⟩
  have hk : d + e ≤ Nat.log 3 n := Nat.le_log_of_pow_le (by decide) hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) hn).ne'
  calc
    _ ≤ (d + e) * (1 + Nat.log 3 n) := by
      rw [Nat.add_mul, Nat.mul_add d, Nat.mul_one]
      omega
    _ ≤ Nat.log 3 n * (1 + Nat.log 3 n) := Nat.mul_le_mul_right _ hk
    _ ≤ 3 ^ Nat.log 3 n := by rw [Nat.add_comm 1]; exact quadratic_le_pow_three _
    _ ≤ n := Nat.pow_log_le_self 3 hn0

/-- A logarithmic loss bounded independently of the Laurent exponent (or
Taylor index) yields one cutoff for all coefficients at each precision. -/
theorem uniform_of_log_bound {α : Type*}
    (e : ℕ) (a : ℕ → α → R)
    (h : ∀ n k, a n k ∈ I ^ (n - e * (1 + Nat.log 3 n))) :
    ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k, a n k ∈ I ^ d := by
  intro d
  obtain ⟨N, hN⟩ := log_cutoff e d
  refine ⟨N, fun n hn k ↦ ?_⟩
  exact Ideal.pow_le_pow_right (Nat.le_sub_of_add_le (hN n hn)) (h n k)

/-- One fixed power of the uniformizer suffices to clear all initial losses.
For large degrees the linear gain already pays the full cost. -/
theorem log_clearing (e : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, e * (1 + Nat.log 3 n) ≤ c + n := by
  obtain ⟨N, hN⟩ := log_cutoff e 0
  refine ⟨e * (1 + N), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have := hN n hn
    omega
  · have hlog := Nat.log_le_self 3 n
    exact (Nat.mul_le_mul_left e (Nat.add_le_add_left (by omega) 1)).trans
      (Nat.le_add_right _ n)

theorem Decays.reduce {f : R⟦X⟧} (hf : Decays I f) (d : ℕ) :
    FiniteTail (PowerSeries.map (Ideal.Quotient.mk (I ^ d)) f) := by
  obtain ⟨N, hN⟩ := hf d
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [PowerSeries.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  exact hN n hn

private theorem eq_of_reductions [IsHausdorff I R] {a b : R}
    (h : ∀ d : ℕ, Ideal.Quotient.mk (I ^ d) a = Ideal.Quotient.mk (I ^ d) b) : a = b := by
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro d
  simpa using! h d

/-- Section 4 at all precisions. The denominator and its degree may vary with d. -/
theorem zero_of_rational_reductions [IsHausdorff I R] {f : R⟦X⟧}
    (hf : Decays I f) (hc : PowerSeries.constantCoeff f = 0)
    (hr : ∀ d : ℕ, BoundedAtInfinity (PowerSeries.map (Ideal.Quotient.mk (I ^ d)) f)) :
    f = 0 := by
  refine PowerSeries.ext fun n ↦ eq_of_reductions (I := I) fun d ↦ ?_
  obtain ⟨p, q, he, hdeg, hu⟩ := hr d
  have h := constant_of_finiteTail (hf.reduce d) he hdeg hu
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, map_zero, map_zero] at h
  rw [← PowerSeries.coeff_map, h, map_zero, map_zero, map_zero]

/-- A series has sum a if its partial sums stabilize to a modulo every I^d. -/
def HasAdicSum (I : Ideal R) (u : ℕ → R) (a : R) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, Ideal.Quotient.mk (I ^ d) (∑ i ∈ Finset.range n, u i) =
    Ideal.Quotient.mk (I ^ d) a

variable {u : ℕ → R} {a b : R}

theorem HasAdicSum.unique [IsHausdorff I R] (ha : HasAdicSum I u a)
    (hb : HasAdicSum I u b) : a = b := by
  apply eq_of_reductions (I := I)
  intro d
  obtain ⟨m, hm⟩ := ha d
  obtain ⟨n, hn⟩ := hb d
  exact (hm _ (le_max_left m n)).symm.trans (hn _ (le_max_right m n))

private theorem sum_stable {J : Ideal R} {m n : ℕ} (h : ∀ i ≥ m, u i ∈ J) (hmn : m ≤ n) :
    Ideal.Quotient.mk J (∑ i ∈ Finset.range n, u i) =
      Ideal.Quotient.mk J (∑ i ∈ Finset.range m, u i) := by
  rw [← Finset.sum_range_add_sum_Ico u hmn, map_add, map_sum, map_sum]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) fun i hi ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (h i (Finset.mem_Ico.mp hi).1), add_zero]

/-- A bound on individual terms determines a cutoff for the sum. This removes
the dependence of the cutoff in the definition of convergence on the coefficient. -/
theorem HasAdicSum.at_cutoff (ha : HasAdicSum I u a) {d N : ℕ}
    (hN : ∀ i ≥ N, u i ∈ I ^ d) :
    Ideal.Quotient.mk (I ^ d) (∑ i ∈ Finset.range N, u i) = Ideal.Quotient.mk (I ^ d) a := by
  obtain ⟨m, hm⟩ := ha d
  exact (sum_stable hN (le_max_left N m)).symm.trans (hm _ (le_max_right N m))

/-- I-adic decay suffices for summability over a precomplete ring. -/
theorem exists_adicSum [IsPrecomplete I R]
    (h : ∀ d : ℕ, ∃ N : ℕ, ∀ i ≥ N, u i ∈ I ^ d) :
    ∃ a, HasAdicSum I u a := by
  choose N hN using h
  let s (d : ℕ) := ∑ i ∈ Finset.range (N d), u i
  have hs {m n : ℕ} (hmn : m ≤ n) :
      Ideal.Quotient.mk (I ^ m) (s m) = Ideal.Quotient.mk (I ^ m) (s n) := by
    have hn : ∀ i ≥ N n, u i ∈ I ^ m :=
      fun i hi ↦ Ideal.pow_le_pow_right hmn (hN n i hi)
    exact (sum_stable (hN m) (le_max_left (N m) (N n))).symm.trans
      (sum_stable hn (le_max_right (N m) (N n)))
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' (I := I) s
    (fun {_ _} hmn ↦ by simpa using! hs hmn)
  refine ⟨a, fun d ↦ ⟨N d, fun i hi ↦ (sum_stable (hN d) hi).trans ?_⟩⟩
  change Ideal.Quotient.mk (I ^ d) (s d) = _
  simpa using! ha d

/-- Section 4 for an infinite series of rational terms, for example grouped by
the cycle length. At every precision only a finite sum of rational terms survives. -/
theorem zero_of_rational_sum [IsHausdorff I R] {f : R⟦X⟧} {G : ℕ → R⟦X⟧}
    (hr : ∀ i, BoundedAtInfinity (G i))
    (hG : ∀ d : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ n, PowerSeries.coeff n (G i) ∈ I ^ d)
    (hf : ∀ n, HasAdicSum I (fun i ↦ PowerSeries.coeff n (G i)) (PowerSeries.coeff n f))
    (hd : Decays I f) (hc : PowerSeries.constantCoeff f = 0) :
    f = 0 := by
  apply zero_of_rational_reductions hd hc
  intro d
  obtain ⟨N, hN⟩ := hG d
  have he : PowerSeries.map (Ideal.Quotient.mk (I ^ d)) f =
      PowerSeries.map (Ideal.Quotient.mk (I ^ d)) (∑ i ∈ Finset.range N, G i) := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, map_sum]
    exact ((hf n).at_cutoff fun i hi ↦ hN i hi n).symm
  have hs (m : ℕ) : BoundedAtInfinity (∑ i ∈ Finset.range m, G i) := by
    induction m with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact BoundedAtInfinity.zero
    | succ m ih => rw [Finset.sum_range_succ]; exact ih.add (hr m)
  rw [he]
  exact (hs N).map _

/-- The terms are Laurent polynomials grouped by total parameter degree.
For every precision there is one cutoff for all integer exponents. -/
def Uniform (I : Ideal R) (F : ℕ → R[T;T⁻¹]) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ k : ℤ, (F i).coeff k ∈ I ^ d

variable {F : ℕ → R[T;T⁻¹]}

/-- A single term vanishing modulo an ideal vanishes there in every Taylor degree. -/
theorem expand_mem {J : Ideal R} {p : R[T;T⁻¹]} (hp : ∀ k, p.coeff k ∈ J) (n : ℕ) :
    PowerSeries.coeff n (expand p) ∈ J := by
  have hz : AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk J) p = 0 := by
    refine LaurentPolynomial.ext fun k ↦ ?_
    rw [AddMonoidAlgebra.coeff_mapRingHom, Ideal.Quotient.eq_zero_iff_mem.mpr (hp k)]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map,
    ← expand_map, hz, map_zero, map_zero]

/-- Existence of both projections, without any uniform bound on the pole orders. -/
theorem Uniform.summable [IsPrecomplete I R] (h : Uniform I F) :
    (∃ f : R⟦X⟧, ∀ n, HasAdicSum I (fun i ↦ PowerSeries.coeff n (expand (F i)))
      (PowerSeries.coeff n f)) ∧
    (∀ k, ∃ a, HasAdicSum I (fun i ↦ (F i).coeff k) a) := by
  constructor
  · have ex (n : ℕ) : ∃ a, HasAdicSum I (fun i ↦ PowerSeries.coeff n (expand (F i))) a := by
      apply exists_adicSum
      intro d
      obtain ⟨N, hN⟩ := h d
      exact ⟨N, fun i hi ↦ expand_mem (hN i hi) n⟩
    choose a ha using ex
    exact ⟨PowerSeries.mk a, fun n ↦ by rw [PowerSeries.coeff_mk]; exact ha n⟩
  · intro k
    apply exists_adicSum
    intro d
    obtain ⟨N, hN⟩ := h d
    exact ⟨N, fun i hi ↦ hN i hi k⟩

/-- The common cutoff computes the entire reduced power series as the expansion
of a single Laurent polynomial. Only coefficientwise convergence is required. -/
theorem reduce_expansion {f : R⟦X⟧}
    (hf : ∀ n, HasAdicSum I (fun i ↦ PowerSeries.coeff n (expand (F i)))
      (PowerSeries.coeff n f))
    {d N : ℕ} (hN : ∀ i ≥ N, ∀ k : ℤ, (F i).coeff k ∈ I ^ d) :
    PowerSeries.map (Ideal.Quotient.mk (I ^ d)) f =
      expand (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk (I ^ d))
        (∑ i ∈ Finset.range N, F i)) := by
  rw [expand_map, map_sum]
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, map_sum]
  exact ((hf n).at_cutoff fun i hi ↦ expand_mem (hN i hi) n).symm

/-- Section 5. If the Taylor coefficients decay, the sum of each negative
Laurent coefficient converges to zero. The order of the common denominator
can grow arbitrarily with the required precision. -/
theorem principal_hasSum_zero {f : R⟦X⟧} (hF : Uniform I F)
    (hf : ∀ n, HasAdicSum I (fun i ↦ PowerSeries.coeff n (expand (F i)))
      (PowerSeries.coeff n f))
    (hd : Decays I f) {k : ℤ} (hk : k < 0) :
    HasAdicSum I (fun i ↦ (F i).coeff k) 0 := by
  intro d
  obtain ⟨N, hN⟩ := hF d
  refine ⟨N, fun m hm ↦ ?_⟩
  have h := hd.reduce d
  rw [reduce_expansion hf (N := m) (fun i hi ↦ hN i (hm.trans hi))] at h
  have hp := principal_eq_zero_of_finiteTail h hk
  rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply'] at hp
  rw [map_zero]
  exact hp

/-- Vanishing of each principal coefficient Pₖ over the original separated ring. -/
theorem principal_eq_zero [IsHausdorff I R] {f : R⟦X⟧} (hF : Uniform I F)
    (hf : ∀ n, HasAdicSum I (fun i ↦ PowerSeries.coeff n (expand (F i)))
      (PowerSeries.coeff n f))
    (hd : Decays I f) {k : ℤ} (hk : k < 0)
    (ha : HasAdicSum I (fun i ↦ (F i).coeff k) a) : a = 0 :=
  ha.unique (principal_hasSum_zero hF hf hd hk)

end Turns.Decay
