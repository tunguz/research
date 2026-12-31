import Turns.CircuitBounds
import Turns.CircuitRank
import Turns.CircuitReturn
import Turns.CircuitScaling

/-!
# Two maximizing circuits at a pole

At a feasible scaling the surviving monomials are the ones of zero slack.
Circuits on that subfamily correspond exactly to the original maximizing
circuits when the bound is attained. The lifted norm hypothesis is explicit
in `second_maximizer`, which excludes a unique maximizer by its logarithm.
-/

open Finset PowerSeries

namespace Turns.Circuit

variable {ι κ : Type*} [Fintype ι] {u : ι → κ → ℤ} {a b : ι → ℕ}

section Restriction

variable {S : ι → Prop} [DecidablePred S]

/-- Extend a multiplicity vector by zero on the discarded columns. -/
def extend (S : ι → Prop) [DecidablePred S] (b : Subtype S → ℕ) (i : ι) : ℕ :=
  if h : S i then b ⟨i, h⟩ else 0

theorem extend_supported (b : Subtype S → ℕ) : ∀ i ∈ supp (extend S b), S i := by
  intro i hi
  by_contra h
  exact mem_supp.mp hi (by simp [extend, h])

omit [Fintype ι] in
theorem extend_restrict (b : Subtype S → ℕ) :
    (fun i : Subtype S => extend S b i) = b := by
  funext i
  simp [extend, i.property]

theorem relation_restrict_iff (ha : ∀ i ∈ supp a, S i) :
    IsRelation (fun i : Subtype S => u i) (fun i => a i) ↔ IsRelation u a := by
  unfold IsRelation
  apply forall_congr'
  intro j
  have h := Finset.sum_subtype (univ.filter S) (p := S) (F := inferInstance) (by simp)
    (fun i => (a i : ℤ) * u i j)
  rw [Finset.sum_filter_of_ne] at h
  · rw [h]
  · exact fun i _ hi => ha i (mem_supp.mpr fun he => hi (by simp [he]))

private theorem gcd_restrict (ha : ∀ i ∈ supp a, S i) :
    univ.gcd (fun i : Subtype S => a i) = univ.gcd a := by
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun i _ => ?_
    by_cases hz : a i = 0
    · rw [hz]; exact dvd_zero _
    exact Finset.gcd_dvd (mem_univ (⟨i, ha i (mem_supp.mpr hz)⟩ : Subtype S))
  · exact Finset.dvd_gcd fun i _ => Finset.gcd_dvd (mem_univ i.val)

omit [DecidablePred S] in
private theorem ne_zero_restrict (ha : ∀ i ∈ supp a, S i) :
    (fun i : Subtype S => a i) ≠ 0 ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    exact h rfl
  · intro h hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact hi (congrFun hz ⟨i, ha i (mem_supp.mpr hi)⟩)

private theorem subset_restrict (ha : ∀ i ∈ supp a, S i) :
    supp (fun i : Subtype S => a i) ⊆ supp (fun i => b i.val) ↔ supp a ⊆ supp b := by
  simp only [Finset.subset_iff, mem_supp]
  exact ⟨fun h i hi => @h ⟨i, ha i (mem_supp.mpr hi)⟩ hi, fun h i => @h i.val⟩

/-- Discarding columns outside a relation does not affect its circuit property. -/
theorem circuit_restrict_iff (ha : ∀ i ∈ supp a, S i) :
    IsCircuit (fun i : Subtype S => u i) (fun i => a i) ↔ IsCircuit u a := by
  unfold IsCircuit IsPrimitive
  rw [relation_restrict_iff ha, ne_zero_restrict ha, gcd_restrict ha]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h b hb hb₀ hba
    have hs : ∀ i ∈ supp b, S i := fun i hi => ha i (hba hi)
    exact (subset_restrict ha).mp (h _ ((relation_restrict_iff hs).mpr hb)
      ((ne_zero_restrict hs).mpr hb₀) ((subset_restrict hs).mpr hba))
  · intro h b hb hb₀ hba
    have hs := extend_supported b
    have he := relation_restrict_iff (u := u) hs
    have hn := ne_zero_restrict hs
    have hsub := subset_restrict (b := a) hs
    have hsub' := subset_restrict (b := extend S b) ha
    rw [extend_restrict] at he hn hsub hsub'
    exact hsub'.mpr (h _ (he.mp hb) (hn.mp hb₀) (hsub.mp hba))

end Restriction

variable {G K : Type*} [Field G] [LinearOrder G] [IsStrictOrderedRing G]
    [Field K] [Algebra ℚ K] [Fintype κ] {d : ι → ℕ} {v : ι → G} {x : κ → G} {s : G}

/-- Monomials whose coefficients survive at the chosen scale and gauge. -/
abbrev Survivor (u : ι → κ → ℤ) (v : ι → G) (d : ι → ℕ) (s : G) (x : κ → G) :=
  {i // slack u v d s x i = 0}

/-- Suppose the lifted unit coefficients on the surviving monomials yield a
multiplicative constant term reducing to one modulo `p`. If any circuit
attains the feasible scale, then another circuit attains the same maximum.

For the pole application `s` is the optimal scale. The hypotheses about the
lift are separate from the linear inequalities, so this statement applies
to any setting in which that reduction is known. -/
theorem second_maximizer {p : ℕ} [Fact p.Prime] {O : Subring K}
    (hO : IntegralAt p O) {N : K⟦X⟧} (hN : OneMod p O N)
    (hd : ∀ i, 0 < d i) (hf : ∀ i, 0 ≤ slack u v d s x i)
    (ha : IsCircuit u a) (hmax : slope v d a = s)
    {c : Survivor u v d s x → K} (hc : ∀ i, c i ≠ 0 ∧ (c i)⁻¹ ∈ O)
    (hlog : ∀ m, coeff m (logOf N) = ctLog (fun i => d i.val) (fun i => u i.val) c m) :
    ∃ b, IsCircuit u b ∧ b ≠ a ∧ slope v d b = s := by
  have hs := (slope_eq_iff_survives hd hf ha.1 ha.2.1).mp hmax
  have ha' := (circuit_restrict_iff hs).mpr ha
  obtain ⟨b, hb, hne⟩ := second_circuit hO hN hc (fun i => hd i.val) hlog ha'
  have hbs := extend_supported b
  have hb' := circuit_restrict_iff (u := u) hbs
  rw [extend_restrict] at hb'
  have he := hb'.mp hb
  refine ⟨_, he, ?_, (slope_eq_iff_survives hd hf he.1 he.2.1).mpr hbs⟩
  intro heq
  exact hne (by rw [← heq, extend_restrict])

section Pressure

variable {p : ℕ} [Fact p.Prime] {O : Subring K} {N : K⟦X⟧} {β : ℚ}

/-- Reduction compatibility needed from the integral norm construction.
Here `N` is the norm formed after lifting the surviving monomials to units.
A zero residue on the scaled pressure side gives a coefficient in `pO` on
the lifted side. The unramified lift makes this a divisibility statement. -/
def CompatibleReduction (p : ℕ) (O : Subring K) (β : ℚ)
    (A : PowerSeries ℚ) (N : K⟦X⟧) : Prop :=
  constantCoeff N = 1 ∧ ∀ n : ℕ, 0 < n →
    (coeff n A ≠ 0 → 0 < (padicValRat p (coeff n A) : ℚ) + n * β) →
      ∃ b : O, coeff n N = (p : K) * (b : K)

omit [Fact p.Prime] [Algebra ℚ K] in
theorem CompatibleReduction.oneMod {A : PowerSeries ℚ}
    (h : CompatibleReduction p O β A N) (hr : ReducesToOne p β A) : OneMod p O N := by
  have he (n : ℕ) : ∃ b : O, coeff n (N - 1) = (p : K) * (b : K) := by
    rw [map_sub, coeff_one]
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn, h.1]⟩
    rw [ite_eq_right hn, sub_zero]
    exact h.2 n (Nat.pos_of_ne_zero hn) (hr.2 n (Nat.pos_of_ne_zero hn))
  choose E hE using he
  refine ⟨h.1, PowerSeries.mk E, ?_⟩
  ext n
  rw [coeff_C_mul, coeff_map, coeff_mk]
  exact hE n

/-- Local restrictions on a pressure match. The arithmetic input is integrality
of the pressure power at the feasible scale. The lifting input is compatibility
of reduction for the norm of the surviving Laurent terms. The nonnegative
scale and the explicit denominator bound need only the arithmetic input. -/
theorem pole_constraints {μ : ℚ} (hμ : μ ≠ 0) {v : ι → ℚ} {x : κ → ℚ}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, 0 ≤ slack u v d β x i)
    (ha : IsCircuit u a) (hmax : slope v d a = β)
    (h : ScaleIntegral p β (unitPower μ⁻¹ unitTail))
    (hO : IntegralAt p O) (hred : CompatibleReduction p O β (unitPower μ⁻¹ unitTail) N)
    {c : Survivor u v d β x → K} (hc : ∀ i, c i ≠ 0 ∧ (c i)⁻¹ ∈ O)
    (hlog : ∀ m, coeff m (logOf N) = ctLog (fun i => d i.val) (fun i => u i.val) c m) :
    0 ≤ β ∧ (∀ m : ℕ, 0 < m → padicValRat p μ = m → threshold p m ≤ β) ∧
    (0 < β → ∃ b, IsCircuit u b ∧ b ≠ a ∧ slope v d b = β) :=
  ⟨pressure_scale_nonneg (inv_ne_zero hμ) h,
    fun _ hm hv => (multiplier_bound hm hv h).2,
    fun hβ => second_maximizer hO (hred.oneMod (pressure_reduces hβ h)) hd hf ha hmax hc hlog⟩

end Pressure

end Turns.Circuit
