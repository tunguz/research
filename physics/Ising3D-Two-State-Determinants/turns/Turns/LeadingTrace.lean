import Turns.CyclicAlgebra
import Turns.Leading
import Turns.LeadingForms
import Turns.LeadingWeights

/-!
# From the three principal parts to the scalar endpoint

We work with the *grouped* coefficients of the expansion in section 5 of
`research/directional_turns/cyclic.md`. A trace word witnesses that its
monomial can occur. Integrality is required after grouping, since individual
words originally carry a divisor `3r`. This file uses the pole bound on each
witness and the explicit decomposition into leading terms and remainders.
-/

namespace Turns.Leading

open Finset

/-- The entries of the transformed matrix, together with the slow straight
parameter `δ`. -/
structure Parameters (F : Type*) where
  α : F
  γ : F
  ξ : F
  η : F
  u₃ : F
  u₄ : F
  δ : F

variable {F : Type*} [NormedField F]

def Parameters.κ (x : Parameters F) := -(x.ξ * x.η)

def Parameters.block (x : Parameters F) :=
  CyclicAlgebra.M x.α x.γ x.ξ x.η x.u₃ x.u₄

structure Parameters.Small (x : Parameters F) : Prop where
  alpha : ‖x.α‖ < 1
  gamma : ‖x.γ‖ < 1
  xi : ‖x.ξ‖ < 1
  eta : ‖x.η‖ < 1
  u₃ : ‖x.u₃‖ < 1
  u₄ : ‖x.u₄‖ < 1
  delta : ‖x.δ‖ < 1

/-- An index in the expansion in powers of `δ` and the six matrix parameters.
The successor permutation may in particular be the cyclic shift. -/
structure TraceIndex where
  len : ℕ
  active : Finset (Fin len)
  next : Equiv.Perm (Fin len)
  axis : Fin len → Fin 3
  degree : ℕ

namespace TraceIndex

variable (w : TraceIndex)

def before := beforeActive w.active w.next

def countα := #{i ∈ w.active ∩ w.before | w.axis i = w.axis (w.next i)}
def countγ := #{i ∈ w.active ∩ w.before | w.axis i ≠ w.axis (w.next i)}
def countξ := #(w.active \ w.before)
def countη := #(w.before \ w.active)
def count₃ := #{i ∈ (w.active ∪ w.before)ᶜ | w.axis i = w.axis (w.next i)}
def count₄ := #{i ∈ (w.active ∪ w.before)ᶜ | w.axis i ≠ w.axis (w.next i)}

def extra : Prop := w.degree ≠ 0 ∨ w.count₃ ≠ 0 ∨ w.count₄ ≠ 0

def slow (x : Parameters F) := x.δ ^ w.degree * x.u₃ ^ w.count₃ * x.u₄ ^ w.count₄

/-- Signs of the cyclic turns are absorbed in the grouped coefficient. -/
def monomial (x : Parameters F) :=
  w.slow x * (x.α ^ w.countα * x.γ ^ w.countγ * x.ξ ^ w.countξ * x.η ^ w.countη)

theorem monomial_eq (x : Parameters F) :
    w.monomial x = (w.slow x * (-1) ^ w.countξ) *
      (x.α ^ w.countα * x.κ ^ w.countξ * x.γ ^ w.countγ) := by
  have hc : w.countη = w.countξ := (xi_eta_counts w.active w.next).symm
  unfold monomial
  rw [hc, mul_assoc _ (x.ξ ^ w.countξ), ← mul_pow,
    show x.ξ * x.η = -1 * x.κ by simp [Parameters.κ], mul_pow]
  ring

theorem weight : w.countα + w.countξ + w.countγ = w.active.card := by
  rw [add_right_comm]
  exact trace_weight w.active w.next w.axis

theorem norm_slow {x : Parameters F} (hx : x.Small) :
    ‖w.slow x‖ ≤ 1 ∧ (w.extra → ‖w.slow x‖ < 1) := by
  have hδ := pow_le_one₀ (norm_nonneg _) hx.delta.le (n := w.degree)
  have h₃ := pow_le_one₀ (norm_nonneg _) hx.u₃.le (n := w.count₃)
  have h₄ := pow_le_one₀ (norm_nonneg _) hx.u₄.le (n := w.count₄)
  have ha : 0 ≤ ‖x.δ‖ ^ w.degree := pow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ ‖x.u₃‖ ^ w.count₃ := pow_nonneg (norm_nonneg _) _
  have hc : 0 ≤ ‖x.u₄‖ ^ w.count₄ := pow_nonneg (norm_nonneg _) _
  unfold slow
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have h₁₂ := (mul_le_of_le_one_right ha h₃).trans hδ
  have h := mul_le_of_le_one_right (mul_nonneg ha hb) h₄
  refine ⟨h.trans h₁₂, ?_⟩
  rintro (hne | hne | hne)
  · exact (h.trans (mul_le_of_le_one_right ha h₃)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hx.delta hne)
  · exact (h.trans (mul_le_of_le_one_left hb hδ)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hx.u₃ hne)
  · exact (mul_le_of_le_one_left hc h₁₂).trans_lt (pow_lt_one₀ (norm_nonneg _) hx.u₄ hne)

open CyclicAlgebra

def state (i : Fin w.len) : Axis ⊕ Axis :=
  if i ∈ w.active then .inl (w.axis i) else .inr (w.axis i)

/-- The sign or zero from a change of label, and one for transitions
within either label. -/
def turnSign (F : Type*) [NormedField F] (i : Fin w.len) : F :=
  if (i ∈ w.active ↔ i ∈ w.before) then 1 else K (w.axis i) (w.axis (w.next i))

private def entry (x : Parameters F) (i : Fin w.len) : F :=
  if i ∈ w.active then
    if i ∈ w.before then
      if w.axis i = w.axis (w.next i) then x.α else x.γ
    else x.ξ
  else if i ∈ w.before then x.η
  else if w.axis i = w.axis (w.next i) then x.u₃ else x.u₄

private theorem D_entry (a b : F) (i j : Axis) : D a b i j = if i = j then a else b := by
  fin_cases i <;> fin_cases j <;> simp [D, H]

private theorem block_entry (x : Parameters F) (i : Fin w.len) :
    x.block (w.state i) (w.state (w.next i)) = w.turnSign F i * w.entry x i := by
  by_cases ha : i ∈ w.active <;> by_cases hb : w.next i ∈ w.active <;>
    simp [Parameters.block, M, state, entry, turnSign, before, beforeActive,
      ha, hb, D_entry, mul_comm]

private theorem prod_entry (x : Parameters F) :
    x.δ ^ w.degree * ∏ i, w.entry x i = w.monomial x := by
  simp only [entry, prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, prod_const,
    univ_inter, ← compl_eq_univ_sdiff]
  have h₁ : w.activeᶜ ∩ w.before = w.before \ w.active := by
    rw [sdiff_eq_inter_compl, inter_comm]
  have h₂ : w.activeᶜ \ w.before = (w.active ∪ w.before)ᶜ := by
    rw [sdiff_eq_inter_compl, compl_union]
  rw [h₁, h₂]
  unfold monomial slow countα countγ countξ countη count₃ count₄
  ring

/-- A trace product of actual entries, with the selected degree of δ. -/
def traceProduct (x : Parameters F) : F :=
  x.δ ^ w.degree * ∏ i, x.block (w.state i) (w.state (w.next i))

theorem traceProduct_eq (x : Parameters F) :
    w.traceProduct x = (∏ i, w.turnSign F i) * w.monomial x := by
  simp only [traceProduct, w.block_entry, prod_mul_distrib]
  rw [mul_left_comm, w.prod_entry]

theorem norm_sign (F : Type*) [NormedField F] :
    ‖∏ i, w.turnSign F i‖ ≤ 1 := by
  have hK (i j : Axis) : ‖(K : Block F) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [K]
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
  intro i _
  unfold turnSign
  split
  · exact norm_one.le
  · exact hK _ _

end TraceIndex

/-- A convergent series of integral monomials supported by trace words.
`removed` specifies the bidegrees whose terms without slow factors have
already been included in the explicit leading expression. -/
def TraceRemainder (x : Parameters F) (k : ℕ) (removed : ℕ → ℕ → Prop) (r : F) : Prop :=
  ∃ (ι : Type) (f : ι → F), HasSum f r ∧ ∀ s, ∃ (w : TraceIndex) (c : F),
    f s = c * w.traceProduct x ∧ ‖c‖ ≤ 1 ∧ k ≤ poleBound (activeWord w.active w.axis) ∧
    (removed (w.countα + w.countξ) w.countγ → w.extra)

theorem TraceRemainder.remainder {x : Parameters F} {k : ℕ} {removed : ℕ → ℕ → Prop} {r : F}
    (h : TraceRemainder x k removed r) (hx : x.Small) (hk : 0 < k) :
    Remainder x.α x.κ x.γ (k + 1) removed r := by
  obtain ⟨ι, f, hf, hterms⟩ := h
  refine ⟨ι, f, hf, ?_⟩
  intro s
  obtain ⟨w, c, he, hc, hp, hs⟩ := hterms s
  let a := c * ∏ i, w.turnSign F i
  have ha : ‖a‖ ≤ 1 := by
    unfold a
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (w.norm_sign F)).trans hc
  have hcoeff : ‖a * (w.slow x * (-1) ^ w.countξ)‖ ≤ ‖w.slow x‖ := by
    rw [norm_mul, norm_mul (w.slow x), norm_pow, norm_neg, norm_one, one_pow, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  obtain ⟨hslow, hstrict⟩ := w.norm_slow hx
  refine ⟨w.countα, w.countξ, w.countγ, a * (w.slow x * (-1) ^ w.countξ),
    ?_, hcoeff.trans hslow, ?_, ?_, fun hrem => hcoeff.trans_lt (hstrict (hs hrem))⟩
  · rw [he, w.traceProduct_eq, ← mul_assoc c, w.monomial_eq, ← mul_assoc (c * _)]
  · rw [w.weight]
    exact positivePole_weight hk hp
  · rw [w.weight]
    exact leastWeight_noGamma w.active w.next w.axis hp

/-- The alternating contribution comes from all indexed pure words. The
division is exact over ℕ before mapping into the field. -/
noncomputable def twoAxisForm (γ : F) : F :=
  (((∑ w : {w : Fin 10 → Fin 3 // PureTen w},
    ∏ j ∈ usedAxes w.val, axisNumerator (visits w.val j)) / (3 * 10) : ℕ) : F) * γ ^ 10

theorem twoAxisForm_eq (γ : F) : twoAxisForm γ = 980 * γ ^ 10 := by
  rw [twoAxisForm, pureTen_coefficient, Nat.mul_div_cancel_left _ (by decide), Nat.cast_ofNat]

/-- The three expansions at a point, with the principal coefficients
`P k` kept separate from the condition that they vanish. -/
structure PrincipalParts (x : Parameters F) (P : ℕ → F) : Prop where
  first : TraceRemainder x 1 (fun n l => n + l = 2) (P 1 - singleAxisForm 1 x.α x.κ)
  second : TraceRemainder x 2 (fun n l => n + l = 3) (P 2 - singleAxisForm 2 x.α x.κ)
  eighth : TraceRemainder x 8 (fun n l => n = 0 ∧ l = 10) (P 8 - twoAxisForm x.γ)

variable [IsUltrametricDist F]

/-- Convergence, integrality, the trace support and the specified leading
contributions suffice when the principal parts vanish. -/
theorem PrincipalParts.vanish {x : Parameters F} {P : ℕ → F}
    (h : PrincipalParts x P) (h₃ : ‖(3 : F)‖ < 1) (hx : x.Small)
    (h1 : P 1 = 0) (h2 : P 2 = 0) (h8 : P 8 = 0) :
    x.α = 0 ∧ x.γ = 0 ∧ x.ξ * x.η = 0 := by
  have he₁ := h.first.remainder hx (by decide)
  have he₂ := h.second.remainder hx (by decide)
  have he₈ := h.eighth.remainder hx (by decide)
  rw [h1, zero_sub, singleAxis_first] at he₁
  rw [h2, zero_sub, singleAxis_second] at he₂
  rw [h8, zero_sub, twoAxisForm_eq] at he₈
  exact leading_vanish (κ := x.κ) h₃ hx.alpha hx.gamma hx.xi hx.eta rfl he₁ he₂ he₈

open CyclicAlgebra in
/-- The order-two relation and the inverse transformation reduce the
original blocks to the scalar nonbacktracking endpoint. -/
theorem PrincipalParts.scalar_endpoint {x : Parameters F} {P : ℕ → F}
    {U : Full F} {c₁ x₁ u v c₂ x₂ : F}
    (hu : IsUnit (1 - U * M c₁ x₁ u v c₂ x₂).det)
    (ht : transform U (M c₁ x₁ u v c₂ x₂) = x.block)
    (hrev : c₁ ^ 2 + c₂ ^ 2 = 0)
    (h : PrincipalParts x P) (h₃ : ‖(3 : F)‖ < 1) (hx : x.Small)
    (h1 : P 1 = 0) (h2 : P 2 = 0) (h8 : P 8 = 0) :
    c₁ = 0 ∧ x₁ = 0 ∧ u * v = 0 ∧ c₂ = 0 := by
  obtain ⟨ha, hg, hxy⟩ := h.vanish h₃ hx h1 h2 h8
  exact CyclicAlgebra.scalar_endpoint hu ht ha hg hxy hrev

end Turns.Leading
