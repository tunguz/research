import Magnetization.RCGraph
import Magnetization.SpinFlip
import Magnetization.TorusGraph

/-!
# Conditioning the ghost and expanding the spin moments into currents

The spin convention is that a set is the set of negative spins. Thus the sets
`sites s` and `full s` have the same physical signs but opposite ghost signs.
Complementation identifies the two contributions to every even observable.
-/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

theorem torus_oriented {L : ℕ} [NeZero L] (hL : 3 ≤ L) : Oriented (torusEdges L) := by
  constructor
  · rintro ⟨x, y⟩ hxy
    obtain ⟨i, rfl⟩ := mem_torusEdges.mp hxy
    exact fun he => infraUnit_ne_zero (L := L) (by omega) i (left_eq_add.mp he)
  · rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv he
    obtain ⟨i, rfl⟩ := mem_torusEdges.mp hxy
    obtain ⟨j, rfl⟩ := mem_torusEdges.mp huv
    have h := infra_bond_injective L hL (a₁ := (x,i)) (a₂ := (u,j)) he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

noncomputable section
variable {V : Type} [DecidableEq V]

/-- Boltzmann weight on the enlarged graph with no external field. -/
def spinWeight (E : Finset (V × V)) (K h : ℝ) (S σ : Finset (Option V)) : ℝ :=
  Real.exp (∑ e ∈ bonds E S, J K h e * pairSpin σ e)

@[simp] theorem spin_some (σ : Finset (Option V)) (i : V) :
    spin σ (some i) = spin (real σ) i := by simp [spin]

@[simp] theorem spin_ghost_plus (s : Finset V) : spin (sites s) none = 1 := by simp [spin]

@[simp] theorem spin_ghost_minus (s : Finset V) : spin (full s) none = -1 := by simp [spin]

private theorem energy_sites (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A : Finset V) (σ : Finset (Option V)) :
    (∑ e ∈ (edges E A).image bond, J K h e * pairSpin σ e) =
      K * ∑ e ∈ edges E A, pair (real σ) e := by
  rw [sum_image, mul_sum]
  · refine sum_congr rfl fun e _ => ?_
    rw [J_bond]
    change K * (spin σ (some e.1) * spin σ (some e.2)) = _
    rw [spin_some, spin_some]
    rfl
  · exact fun _ ha _ hb => hE.bond_inj (mem_filter.mp ha).1 (mem_filter.mp hb).1

theorem weight_sites (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A s : Finset V) :
    spinWeight E K h (sites A) (sites s) = boltz E K 0 A s := by
  rw [spinWeight, bonds_sites, energy_sites E hE, real_sites, boltz, zero_mul, add_zero]

theorem weight_full (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A : Finset V) (σ : Finset (Option V)) :
    spinWeight E K h (full A) σ = boltz E K (h * spin σ none) A (real σ) := by
  rw [spinWeight, bonds_full, sum_union (bond_spoke_disjoint _ _),
    energy_sites E hE, sum_image spoke_inj.injOn, boltz, mul_sum (s := A)]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [J_spoke]
  change h * (spin σ (some i) * spin σ none) = _
  rw [spin_some]
  ring

theorem weight_plus (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A s : Finset V) :
    spinWeight E K h (full A) (sites s) = boltz E K h A s := by
  rw [weight_full E hE, spin_ghost_plus, mul_one, real_sites]

theorem weight_minus (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A s : Finset V) :
    spinWeight E K h (full A) (full s) = boltz E K (-h) A s := by
  rw [weight_full E hE, spin_ghost_minus, mul_neg_one, real_full]

/-- Sum an observable invariant under the simultaneous reversal of all spins. -/
theorem sum_full_even (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A : Finset V) (f : Finset (Option V) → ℝ)
    (hf : ∀ s ∈ A.powerset, f (full s) = f (sites (A \ s))) :
    (∑ σ ∈ (full A).powerset, f σ * spinWeight E K h (full A) σ) =
      2 * ∑ s ∈ A.powerset, f (sites s) * boltz E K h A s := by
  rw [sum_full, two_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [weight_plus E hE]
  · refine sum_nbij' (fun s => A \ s) (fun s => A \ s)
      (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs))
      (fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)) ?_
    intro s hs
    rw [hf s hs, weight_minus E hE, boltz_neg]

/-- Expansion of the vacuum sector, before summing over the ghost sign. -/
theorem Z_spin (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (S : Finset (Option V)) :
    2 ^ S.card * currentSum (bonds E S) (J K h) ∅ =
      ∑ σ ∈ S.powerset, spinWeight E K h S σ := by
  have eq := sum_prod_spin_mul_exp_eq S (bonds E S) (J K h) (bonds_valid E hE S)
    (fun e _ => J_nn hK hh e) ∅ (empty_subset _)
  simpa only [coe_empty, prod_empty, one_mul, spinWeight] using eq.symm

/-- Expansion of the two-mark sector; repeated marks are removed in pairs. -/
theorem pair_spin (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (S : Finset (Option V))
    (i j : Option V) (hi : i ∈ S) (hj : j ∈ S) :
    2 ^ S.card * currentSum (bonds E S) (J K h) (marks i j) =
      ∑ σ ∈ S.powerset, spin σ i * spin σ j * spinWeight E K h S σ := by
  by_cases he : i = j
  · subst j
    rw [marks_self, Z_spin E hE hK hh]
    refine sum_congr rfl fun σ _ => ?_
    have hs : spin σ i * spin σ i = 1 := by unfold spin; split <;> simp
    rw [hs, one_mul]
  · have eq := sum_prod_spin_mul_exp_eq S (bonds E S) (J K h) (bonds_valid E hE S)
      (fun e _ => J_nn hK hh e) {i, j} (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩)
    simpa only [coe_insert, coe_singleton, prod_pair he, marks, ite_eq_right he, spinWeight]
      using eq.symm

theorem Z_sites (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) :
    currentSum (bonds E (sites A)) (J K h) ∅ = part E K 0 A / 2 ^ A.card := by
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ A.card ≠ 0), mul_comm]
  simpa only [card_sites, sum_sites, weight_sites E hE, part] using Z_spin E hE hK hh (sites A)

private theorem double_cancel {a b : ℝ} {n : ℕ}
    (he : 2 ^ (n + 1) * a = 2 * b) : a = b / 2 ^ n := by
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ n ≠ 0), mul_comm]
  rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc] at he
  exact mul_left_cancel₀ two_ne_zero he

theorem Z_full (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) :
    currentSum (bonds E (full A)) (J K h) ∅ = part E K h A / 2 ^ A.card := by
  have eq := sum_full_even E hE K h A (fun _ => 1) (fun _ _ => rfl)
  simp only [one_mul] at eq
  apply double_cancel
  simpa only [card_full, part] using (Z_spin E hE hK hh (full A)).trans eq

theorem pair_sites (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V)
    (i j : V) (hi : i ∈ A) (hj : j ∈ A) :
    currentSum (bonds E (sites A)) (J K h) (marks (some i) (some j)) =
      pairNum E K 0 A i j / 2 ^ A.card := by
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ A.card ≠ 0), mul_comm]
  simpa only [card_sites, sum_sites, weight_sites E hE, pairNum, spin_some, real_sites] using
    pair_spin E hE hK hh (sites A) (some i) (some j) (mem_sites.mpr hi) (mem_sites.mpr hj)

theorem pair_full (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V)
    (i j : V) (hi : i ∈ A) (hj : j ∈ A) :
    currentSum (bonds E (full A)) (J K h) (marks (some i) (some j)) =
      pairNum E K h A i j / 2 ^ A.card := by
  have eq := sum_full_even E hE K h A (fun σ => spin σ (some i) * spin σ (some j)) (by
    intro s _
    simp only [spin_some, real_full, real_sites, siteField_spin_sdiff A s hi,
      siteField_spin_sdiff A s hj, neg_mul_neg])
  apply double_cancel
  simpa only [card_full, pairNum, spin_some, real_sites] using
    (pair_spin E hE hK hh (full A) (some i) (some j) (mem_full.mpr hi) (mem_full.mpr hj)).trans eq

theorem mean_full (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i : V) (hi : i ∈ A) :
    currentSum (bonds E (full A)) (J K h) (marks (some i) none) =
      meanNum E K h A i / 2 ^ A.card := by
  have eq := sum_full_even E hE K h A (fun σ => spin σ (some i) * spin σ none) (by
    intro s _
    simp only [spin_some, real_full, real_sites, siteField_spin_sdiff A s hi,
      spin_ghost_plus, spin_ghost_minus, mul_neg_one, mul_one])
  apply double_cancel
  simpa only [card_full, meanNum, spin_some, real_sites, spin_ghost_plus, mul_one] using
    (pair_spin E hE hK hh (full A) (some i) none (mem_full.mpr hi) none_mem_full).trans eq

theorem pair_ratio (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V)
    (i j : V) (hi : i ∈ A) (hj : j ∈ A) :
    currentSum (bonds E (full A)) (J K h) (marks (some i) (some j)) /
      currentSum (bonds E (full A)) (J K h) ∅ = pairNum E K h A i j / part E K h A := by
  rw [pair_full E hE hK hh A i j hi hj, Z_full E hE hK hh, div_div_div_cancel_right₀]
  positivity

theorem mean_ratio (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i : V) (hi : i ∈ A) :
    currentSum (bonds E (full A)) (J K h) (marks (some i) none) /
      currentSum (bonds E (full A)) (J K h) ∅ = mean E K h A i := by
  rw [mean_full E hE hK hh A i hi, Z_full E hE hK hh, div_div_div_cancel_right₀, mean]
  positivity

/-- Unnormalized weight of a prescribed ghost sign and physical spin restriction.
Here `u` is the set of negative spins on `T`. -/
def pinnedWeight (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) (ε : ℝ) : ℝ :=
  ∑ σ ∈ (full A).powerset, if spin σ none = ε ∧ real σ ∩ T = u then
    spinWeight E K h (full A) σ else 0

/-- The conditional spin marginal on `T` given the ghost sign `ε`. -/
def ghostConditional (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) (ε : ℝ) : ℝ :=
  pinnedWeight E K h A T u ε / pinnedWeight E K h A ∅ ∅ ε

theorem pinned_plus (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A T u : Finset V) :
    pinnedWeight E K h A T u 1 = marg E K h A T u := by
  rw [pinnedWeight, sum_full]
  norm_num [marg, weight_plus E hE]

theorem pinned_minus (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A T u : Finset V) :
    pinnedWeight E K h A T u (-1) = marg E K (-h) A T u := by
  rw [pinnedWeight, sum_full]
  norm_num [marg, weight_minus E hE]

theorem ghost_sign_half (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A : Finset V) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    pinnedWeight E K h A ∅ ∅ ε /
      (∑ σ ∈ (full A).powerset, spinWeight E K h (full A) σ) = 1 / 2 := by
  have eq : pinnedWeight E K h A ∅ ∅ ε = part E K h A := by
    rcases hε with rfl | rfl
    · rw [pinned_plus E hE]
      simp [marg, part]
    · rw [pinned_minus E hE, ← part_neg E K h A]
      simp [marg, part]
  have he := sum_full_even E hE K h A (fun _ => 1) (fun _ _ => rfl)
  simp only [one_mul] at he
  rw [eq, he, ← part]
  have hp := part_pos E K h A
  field_simp

theorem conditional_plus (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A T u : Finset V) :
    ghostConditional E K h A T u 1 = law E K h A T u := by
  rw [ghostConditional, pinned_plus E hE, pinned_plus E hE, law]
  simp [marg, part]

theorem conditional_minus (E : Finset (V × V)) (hE : Oriented E)
    (K h : ℝ) (A T u : Finset V) :
    ghostConditional E K h A T u (-1) = law E K (-h) A T u := by
  rw [ghostConditional, pinned_minus E hE, pinned_minus E hE, law]
  simp [marg, part]

end
end Magnetization.RC
