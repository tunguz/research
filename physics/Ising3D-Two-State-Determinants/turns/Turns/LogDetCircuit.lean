import Turns.Orders
import Turns.CircuitRank
import Turns.LogDetSupport
import Turns.CircuitReturn

/-! # Circuits of the actual walk determinant

Index the nonconstant monomials of `det(I - X D T)` by their degree and Laurent
exponent after cancellation. This supplies the finite family needed for
`Circuit.ctLog`. The pressure coefficients at orders two, four and six force
at least two distinct circuits in this family. This assertion concerns the
whole support. Additional hypotheses on a reduction are needed to conclude
that two circuits maximize the same local slope.
-/

open PowerSeries

noncomputable section

namespace Turns.Walk

variable {K : Type*} [CommRing K]

/-- The positive degrees and Laurent exponents whose coefficients survive cancellation. -/
abbrev PositiveSupport (P : PowerSeries (Laurent K)) :=
  {i : ℕ × Site // 0 < i.1 ∧ (coeff i.1 P).coeff i.2 ≠ 0}

namespace PositiveSupport

variable (P : PowerSeries (Laurent K))

def degree (i : PositiveSupport P) : ℕ := i.val.1
def shift (i : PositiveSupport P) : Site := i.val.2
/-- The sign convention in `Circuit.terms` writes the full series as `1 - terms`. -/
def weight (i : PositiveSupport P) : K := -(coeff i.val.1 P).coeff i.val.2

theorem degree_pos (i : PositiveSupport P) : 0 < degree P i := i.property.1
theorem weight_ne_zero (i : PositiveSupport P) : weight P i ≠ 0 := neg_ne_zero.mpr i.property.2

variable {K : Type*} [Field K] (P : PowerSeries (Laurent K)) [Fintype (PositiveSupport P)]

private theorem terms_coeff (n : ℕ) (g : Site) :
    (coeff n (Circuit.terms (degree P) (shift P) (weight P))).coeff g =
      if n = 0 then 0 else -(coeff n P).coeff g := by
  rw [Circuit.terms, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hx (i : PositiveSupport P) (h : i.val ≠ (n, g)) :
      (coeff n (C (AddMonoidAlgebra.single (shift P i) (weight P i)) * X ^ degree P i)).coeff g =
        0 := by
    rw [coeff_C_mul_X_pow]
    split
    · rename_i h'
      have hg : shift P i ≠ g := fun he => h (Prod.ext h'.symm he)
      simp [hg, AddMonoidAlgebra.coeff_single]
    · rfl
  by_cases h : 0 < n ∧ (coeff n P).coeff g ≠ 0
  · let i : PositiveSupport P := ⟨(n, g), h⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => hx j fun he => hj (Subtype.ext he))]
    simp [degree, shift, weight, i, h.1.ne', AddMonoidAlgebra.coeff_single]
  · rw [Finset.sum_eq_zero (fun i _ => hx i fun he => h (by
      have hp := i.property
      rw [he] at hp
      exact hp))]
    by_cases hn : n = 0
    · simp [hn]
    · have hz : (coeff n P).coeff g = 0 := by
        by_contra hz
        exact h ⟨Nat.pos_of_ne_zero hn, hz⟩
      simp [hz]

/-- Recover the series by summing each nonzero positive-degree monomial once. -/
theorem expansion (h₀ : constantCoeff P = 1) :
    P = 1 - Circuit.terms (degree P) (shift P) (weight P) := by
  ext n g
  rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, terms_coeff]
  by_cases hn : n = 0
  · simp [hn, h₀]
  · simp [coeff_one, hn]

end PositiveSupport

private theorem finite_of_det (P : PowerSeries (Laurent K)) (T : Blocks K)
    (he : P = LogDet.detSeries (symbol T)) :
    Finite (PositiveSupport P) := by
  have hf := Set.finite_range fun s : Finset State => (s.card, ∑ i ∈ s, step i.1)
  refine show Set.Finite {i : ℕ × Site | 0 < i.1 ∧ (coeff i.1 P).coeff i.2 ≠ 0} from hf.subset ?_
  rintro ⟨n, g⟩ ⟨_, hn⟩
  obtain ⟨s, hsn, hsg⟩ := LogDet.detSeries_support (fun i : State => step i.1)
    (Matrix.of fun i j : State => T i.1 j.1 i.2 j.2) n g P he hn
  exact ⟨s, Prod.ext hsn hsg⟩

variable {K : Type*} [Field K]

/-- The finite index type of nonconstant monomials of the walk determinant. -/
abbrev DetTerm (T : Blocks K) := PositiveSupport (LogDet.detSeries (symbol T))

instance detTermFintype (T : Blocks K) : Fintype (DetTerm T) :=
  @Fintype.ofFinite _ (finite_of_det _ T rfl)

namespace DetTerm

variable (T : Blocks K)

abbrev degree := PositiveSupport.degree (LogDet.detSeries (symbol T))
abbrev shift := PositiveSupport.shift (LogDet.detSeries (symbol T))
abbrev weight := PositiveSupport.weight (LogDet.detSeries (symbol T))

theorem degree_pos (i : DetTerm T) : 0 < degree T i := i.property.1

theorem weight_ne_zero (i : DetTerm T) : weight T i ≠ 0 := neg_ne_zero.mpr i.property.2

/-- The degree, coordinate and parity bounds for every surviving monomial. -/
theorem geometry (i : DetTerm T) :
    degree T i ≤ 12 ∧ (∀ j, -2 ≤ shift T i j ∧ shift T i j ≤ 2) ∧
      (degree T i : ℤ) ≡ (∑ j, shift T i j) [ZMOD 2] :=
  detSeries_support T i.val.1 i.val.2 i.property.2

/-- Every zero-displacement relation has even total degree. -/
theorem even_return {a : DetTerm T → ℕ} (ha : Circuit.IsRelation (shift T) a) :
    Even (Circuit.returnDegree (degree T) a) :=
  Circuit.even_returnDegree (fun i => Int.modEq_iff_dvd.mp (geometry T i).2.2.symm) ha

/-- Expand the determinant in the convention used for the circuit calculations. -/
theorem expansion :
    LogDet.detSeries (symbol T) = 1 - Circuit.terms (degree T) (shift T) (weight T) :=
  PositiveSupport.expansion _ (LogDet.constantCoeff_detSeries _)

theorem ctLog_eq [Algebra ℚ K] (n : ℕ) :
    Circuit.ctLog (degree T) (shift T) (weight T) n =
      (coeff n (logOf (LogDet.detSeries (symbol T)))).coeff 0 := by
  conv_rhs => rw [expansion T]
  rfl

/-- The logarithm of the finite monomial expansion gives the usual walk moments. -/
theorem ctLog_mul [Algebra ℚ K] (n : ℕ) :
    ((n : K) + 1) * Circuit.ctLog (degree T) (shift T) (weight T) (n + 1) =
      - moment T (n + 1) := by
  rw [ctLog_eq]
  have h := LogDet.coeff_logDet_mul (symbol T) n
  have e : (n : Laurent K) + 1 = AddMonoidAlgebra.single 0 ((n : K) + 1) := by
    change _ = algebraMap K (Laurent K) ((n : K) + 1)
    rw [map_add, map_natCast, map_one]
  rw [e, mul_comm] at h
  have h' := congrArg (fun f : Laurent K => f.coeff 0) h
  simpa only [AddMonoidAlgebra.coeff_single_mul_apply, moment, neg_zero, zero_add,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] using h'

end DetTerm

/-- A nonzero walk moment forces a circuit supported on at most four monomials. -/
theorem exists_circuit_of_moment [Algebra ℚ K] (T : Blocks K) (n : ℕ)
    (hn : moment T (n + 1) ≠ 0) :
    ∃ a, Circuit.IsCircuit (DetTerm.shift T) a ∧ (Circuit.supp a).card ≤ 4 ∧
      0 < Circuit.returnDegree (DetTerm.degree T) a ∧
      Even (Circuit.returnDegree (DetTerm.degree T) a) := by
  have h : Circuit.ctLog (DetTerm.degree T) (DetTerm.shift T) (DetTerm.weight T) (n + 1) ≠ 0 := by
    intro hz
    have ht := DetTerm.ctLog_mul T n
    rw [hz, mul_zero] at ht
    exact hn (neg_eq_zero.mp ht.symm)
  obtain ⟨a, ha⟩ := Circuit.exists_circuit_of_ctLog_ne_zero (DetTerm.degree_pos T) (Nat.succ_pos n) h
  exact ⟨a, ha, ha.card_supp_le_four,
    Circuit.returnDegree_pos (DetTerm.degree_pos T) ha.2.1, DetTerm.even_return T ha.1⟩

/-- The order-four coefficient of the cubic pressure guarantees a circuit. -/
theorem IsingIdentity.exists_circuit {μ : ℂ} {T : Blocks ℂ} (h : IsingIdentity μ T) :
    ∃ a, Circuit.IsCircuit (DetTerm.shift T) a ∧ (Circuit.supp a).card ≤ 4 ∧
      0 < Circuit.returnDegree (DetTerm.degree T) a ∧
      Even (Circuit.returnDegree (DetTerm.degree T) a) := by
  apply exists_circuit_of_moment T 3
  intro hz
  have hf := h.four
  change moment T 4 = 0 at hz
  rw [hz, mul_zero] at hf
  norm_num at hf

/-- With a unique circuit, the order of each nonzero coefficient is divisible by the
return degree, and every positive multiple contributes. Orders four and six would
therefore force a nonzero term in degree two. -/
private theorem second_of_three_coeffs {ι : Type*} [Fintype ι] [Algebra ℚ K]
    {d : ι → ℕ} {u : ι → Site} {c : ι → K} (hd : ∀ i, 0 < d i) (hc : ∀ i, c i ≠ 0)
    (h₂ : Circuit.ctLog d u c 2 = 0) (h₄ : Circuit.ctLog d u c 4 ≠ 0)
    (h₆ : Circuit.ctLog d u c 6 ≠ 0) {a : ι → ℕ} (ha : Circuit.IsCircuit u a) :
    ∃ b, Circuit.IsCircuit u b ∧ b ≠ a := by
  by_contra! hu
  have hd₄ : Circuit.returnDegree d a ∣ 4 :=
    by_contra fun h => h₄ (Circuit.ctLog_eq_zero_of_not_dvd c hd ha hu h)
  have hd₆ : Circuit.returnDegree d a ∣ 6 :=
    by_contra fun h => h₆ (Circuit.ctLog_eq_zero_of_not_dvd c hd ha hu h)
  have hd₂ : Circuit.returnDegree d a ∣ 2 := Nat.dvd_sub hd₆ hd₄
  obtain ⟨k, hk⟩ := hd₂
  have hk' : 0 < k := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hk
    contradiction)
  rw [hk, mul_comm, Circuit.ctLog_single_circuit c hd ha hu k hk'] at h₂
  have hB : Circuit.B a k / (k : ℚ) ≠ 0 :=
    div_ne_zero (Circuit.B_ne_zero ha.2.1 _) (Nat.cast_ne_zero.mpr hk'.ne')
  exact mul_ne_zero (neg_ne_zero.mpr ((map_ne_zero (algebraMap ℚ K)).mpr hB))
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i))) h₂

/-- The Ising identity expressed through the determinant’s monomial expansion. -/
theorem IsingIdentity.ctLog {μ : ℂ} {T : Blocks ℂ} (h : IsingIdentity μ T) (n : ℕ) :
    μ * Circuit.ctLog (DetTerm.degree T) (DetTerm.shift T) (DetTerm.weight T) (n + 1) =
      (Pressure.coeff (n + 1) : ℂ) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [← mul_right_inj' hn, mul_left_comm, DetTerm.ctLog_mul, mul_neg, ← neg_mul]
  exact h.order n

/-- For an exact match, two distinct circuits occur among the monomials of the determinant. -/
theorem IsingIdentity.two_circuits {μ : ℂ} {T : Blocks ℂ} (h : IsingIdentity μ T) :
    ∃ a b, Circuit.IsCircuit (DetTerm.shift T) a ∧ Circuit.IsCircuit (DetTerm.shift T) b ∧ b ≠ a := by
  have h₂ := h.ctLog 1
  rw [show 1 + 1 = (2 : ℕ) by rfl, Pressure.coeff_two, Rat.cast_zero] at h₂
  have hn (n : ℕ) (hf : Pressure.coeff (n + 1) ≠ 0) :
      Circuit.ctLog (DetTerm.degree T) (DetTerm.shift T) (DetTerm.weight T) (n + 1) ≠ 0 := by
    intro hz
    have he := h.ctLog n
    rw [hz, mul_zero] at he
    exact hf (by exact_mod_cast he.symm)
  obtain ⟨a, ha, _⟩ := h.exists_circuit
  obtain ⟨b, hb, hba⟩ := second_of_three_coeffs (DetTerm.degree_pos T)
    (DetTerm.weight_ne_zero T) ((mul_eq_zero.mp h₂).resolve_left h.nonzero)
    (hn 3 (by norm_num [Pressure.coeff_four])) (hn 5 (by norm_num [Pressure.coeff_six])) ha
  exact ⟨a, b, ha, hb, hba⟩

end Turns.Walk
end
