import Turns.ReversalPolesRows
import Turns.ReversalPolesLocus
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp

/-!
# Weighted charts for the ordinary uniform reversal zeros

The chart certificates express each finite computation as an explicit
polynomial identity or ideal membership. The arguments from those finite
inputs to the geometric classification work over extensions of the prime
field. The reverse direction for the eleven equations is also available in
`Turns.Reversal.eleven_iff`.
-/
noncomputable section
namespace Turns.Reversal.Poles
open MvPolynomial

/-- The first two displayed strata use the original invariant coordinates. -/
def Stratum1 {K : Type*} [Field K] (p : Pt K) : Prop :=
  p 1 = 0 ∧ p 2 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧ p 6 = 0 ∧ p 7 = 0

def Stratum2 {K : Type*} [Field K] (p : Pt K) : Prop :=
  p 2 ≠ 0 ∧ p 1 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧ p 7 = 0 ∧
    p 6 = p 0 * p 2 ∧ p 3 = p 0 ^ 2 - p 2 ^ 2

def Isolated {K : Type*} [Field K] (p : Pt K) : Prop :=
  p 2 ≠ 0 ∧ ∃ j : Fin 7,
    IsPoint j (p 0 / p 2) (p 1 / p 2) (p 4 / p 2 ^ 2) (p 5 / p 2 ^ 2) (p 6 / p 2 ^ 2) ∧
    p 3 = p 6 ^ 2 / p 2 ^ 2 - p 4 ^ 2 / p 2 ^ 2 - p 4 - p 2 ^ 2 ∧
    p 7 = p 1 ^ 2 + p 4

/-- Each equation has its own weight after taking the cube root where necessary. -/
def OrdinaryHomogeneous (R : ℕ → Poly) : Prop :=
  ∀ n, active n → n ≠ 18 →
    IsWeightedHomogeneous weight (row R n) (n / Residue.rootExponent n)

/-- The ordinary chart calculation does not use the divided degree-18 row. -/
def subIdeal (R : ℕ → Poly) (f : Fin 8 → Poly) : Ideal Poly :=
  Ideal.span {g | ∃ n, active n ∧ n ≠ 18 ∧ g = eval₂Hom C f (row R n)}

def bChart (s : Bool) : Fin 8 → Poly :=
  ![X 0, 1, 0, X 3, X 4, X 5, if s then X 4 else -X 4, 1 + X 4]

def eChart (s : Bool) : Fin 8 → Poly :=
  ![X 0, 0, 0, X 3, 1, X 5, if s then 1 else -1, 1]

def baseChart : Fin 8 → Poly :=
  ![X 0, 0, 0, X 3, 0, X 5, 0, 0]

def rChart : Fin 8 → Poly :=
  ![X 0, X 1, 1, X 6^2 - X 4^2 - X 4 - 1, X 4, X 5, X 6, X 1^2 + X 4]

/-- Each equation on the last chart need only hold after taking its 27th
power. The final argument extracts the root over the residue field. -/
def RadicalChecks (J : Ideal Poly) : Prop :=
  let a : Poly := X 0
  let b : Poly := X 1
  let e : Poly := X 4
  let g : Poly := X 5
  let h : Poly := X 6
  (g + b*h + b - e)^27 ∈ J ∧
  (e^2 + b*h - e*h + b)^27 ∈ J ∧
  (b*e - b*h + e*h - b - e)^27 ∈ J ∧
  (a*e - b*h - e*h - b - e)^27 ∈ J ∧
  (b^2 + b*h - e*h + e)^27 ∈ J ∧
  (a*b + b*h + b)^27 ∈ J ∧
  (e*h^2 - a^2 + a*h - b*h + e*h - b)^27 ∈ J ∧
  (b*h^2 - a^2 + a*h - b*h + e*h + b + e)^27 ∈ J ∧
  (a*h^2 - h^3 - a^2 + a*h - b*h + e*h - a - b + e + h)^27 ∈ J ∧
  (a^2*h - h^3 - a^2 + a*h - a + h)^27 ∈ J ∧
  (a^3 - h^3 - a + h)^27 ∈ J

structure ZeroChartChecks (R : ℕ → Poly) : Prop where
  b_unit : ∀ s, 1 ∈ subIdeal R (bChart s)
  e_unit : ∀ s, 1 ∈ subIdeal R (eChart s)
  base : eval₂Hom C baseChart (row R 12) = X 5 ^ 2

structure ChartChecks (R : ℕ → Poly) : Prop where
  b_unit : ∀ s, 1 ∈ subIdeal R (bChart s)
  e_unit : ∀ s, 1 ∈ subIdeal R (eChart s)
  base : eval₂Hom C baseChart (row R 12) = X 5 ^ 2
  radical : RadicalChecks (subIdeal R rChart)

theorem ChartChecks.zero {R : ℕ → Poly} (h : ChartChecks R) : ZeroChartChecks R :=
  ⟨h.b_unit,h.e_unit,h.base⟩

variable {K : Type*} [Field K] [CharP K 3]
variable {R : ℕ → Poly} {p : Pt K}

/-- Weighted scaling of the eight coordinates. -/
def rescale (t : K) (p : Pt K) : Pt K := fun j => t ^ weight j * p j

theorem rescale_eval (t : K) (p : Pt K) {F : Poly} {m : ℕ}
    (h : IsWeightedHomogeneous weight F m) :
    atP (rescale t p) F = t ^ m * atP p F := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d c hw =>
    rw [← hw, atP, atP, eval₂Hom_monomial, eval₂Hom_monomial, Finsupp.weight_apply]
    simp only [rescale, Finsupp.prod, Finsupp.sum, mul_pow, ← pow_mul, smul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp only [Nat.mul_comm (weight _)]
    ring

theorem Ordinary.rescale (h : Ordinary R p) (hh : OrdinaryHomogeneous R) (t : K) :
    Ordinary R (rescale t p) := by
  intro n hn h18
  rw [rescale_eval t p (hh n hn h18), h n hn h18, mul_zero]

theorem eval_sub {f : Fin 8 → Poly} (hf : ∀ i, atP p (f i) = p i) (F : Poly) :
    atP p (eval₂Hom C f F) = atP p F := by
  rw [map_eval₂Hom]
  apply eval₂Hom_congr _ (funext hf) rfl
  exact RingHom.ext fun _ => eval₂Hom_C _ _ _

theorem Ordinary.into_ker (h : Ordinary R p)
    {f : Fin 8 → Poly} (hf : ∀ i, atP p (f i) = p i) :
    subIdeal R f ≤ RingHom.ker (atP p) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨n,hn,h18,rfl⟩
  exact RingHom.mem_ker.mpr ((eval_sub hf _).trans (h n hn h18))

theorem Ordinary.no_unit (h : Ordinary R p) {f : Fin 8 → Poly}
    (hc : 1 ∈ subIdeal R f) (hf : ∀ i, atP p (f i) = p i) : False := by
  have hh := RingHom.mem_ker.mp (h.into_ker hf hc)
  exact one_ne_zero ((map_one _).symm.trans hh)

theorem Ordinary.six (h : Ordinary R p) : p 7 = p 1 ^ 2 + p 4 := by
  have he : p 7 - p 1 ^ 2 - p 4 = 0 := by
    simpa [row, sixth] using h 6 ⟨by decide, by decide, by decide⟩ (by decide)
  linear_combination he

theorem Ordinary.four (h : Ordinary R p) :
    p 2 ^ 4 + p 2 ^ 2 * p 3 + p 2 ^ 2 * p 4 + p 4 ^ 2 - p 6 ^ 2 = 0 := by
  have he : atP p fourth = 0 := h 4 ⟨by decide,by decide,by decide⟩ (by decide)
  rw [fourth_after h.six] at he
  simpa [H, chart] using he

theorem Ordinary.signs (h : Ordinary R p) (hr : p 2 = 0) :
    ∃ s : Bool, p 6 = if s then p 4 else -p 4 := by
  have hm : (p 6 - p 4) * (p 6 + p 4) = 0 := by
    have he := h.four
    rw [hr] at he
    linear_combination -he
  rcases mul_eq_zero.mp hm with h | h
  · exact ⟨true, sub_eq_zero.mp h⟩
  exact ⟨false, eq_neg_of_add_eq_zero_left h⟩

theorem Ordinary.at_unit_b (h : Ordinary R p) (hc : ZeroChartChecks R)
    (hr : p 2 = 0) (hb : p 1 = 1) : False := by
  obtain ⟨s,hs⟩ := h.signs hr
  refine h.no_unit (hc.b_unit s) ?_
  intro j
  have hi := h.six
  fin_cases j <;> simp [bChart, hi, hr, hb, hs, apply_ite (atP p)]

theorem Ordinary.at_unit_e (h : Ordinary R p) (hc : ZeroChartChecks R)
    (hr : p 2 = 0) (hb : p 1 = 0) (he : p 4 = 1) : False := by
  obtain ⟨s,hs⟩ := h.signs hr
  refine h.no_unit (hc.e_unit s) ?_
  intro j
  have hi := h.six
  fin_cases j <;> simp [eChart, hi, hr, hb, hs, he, apply_ite (atP p)]

theorem Ordinary.at_base (h : Ordinary R p) (hc : ZeroChartChecks R)
    (hr : p 2 = 0) (hb : p 1 = 0) (he : p 4 = 0) : Stratum1 p := by
  obtain ⟨s,hs⟩ := h.signs hr
  have hh : p 6 = 0 := by simpa [he] using hs
  have hi : p 7 = 0 := by simpa [hb,he] using h.six
  have hg := h 12 ⟨by decide, by decide, by decide⟩ (by decide)
  have hf : ∀ j, atP p (baseChart j) = p j := by
    intro j
    fin_cases j <;> simp [baseChart, hr,hb,he,hh,hi]
  rw [← eval_sub hf, hc.base, map_pow, atP_X, pow_eq_zero_iff (by decide : 2 ≠ 0)] at hg
  exact ⟨hb, hr, he, hg, hh, hi⟩

theorem Ordinary.at_zero_r [IsAlgClosed K] (h : Ordinary R p)
    (hh : OrdinaryHomogeneous R) (hc : ZeroChartChecks R) (hr : p 2 = 0) : Stratum1 p := by
  have hb : p 1 = 0 := by
    by_contra hn
    apply (h.rescale hh (p 1)⁻¹).at_unit_b hc
    · simp [Turns.Reversal.Poles.rescale, hr]
    · simp [Turns.Reversal.Poles.rescale, weight, hn]
  have he : p 4 = 0 := by
    by_contra hn
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (p 4)⁻¹ zero_lt_two
    apply (h.rescale hh u).at_unit_e hc
    · simp [Turns.Reversal.Poles.rescale, hr]
    · simp [Turns.Reversal.Poles.rescale, hb]
    · change u^2 * p 4 = 1
      rw [hu,inv_mul_cancel₀ hn]
  exact h.at_base hc hr hb he

theorem RadicalChecks.eleven {J : Ideal Poly} (hc : RadicalChecks J)
    (hk : J ≤ RingHom.ker (atP p)) : Eleven (p 0) (p 1) (p 4) (p 5) (p 6) := by
  have hv {F : Poly} (hf : F^27 ∈ J) : atP p F = 0 := by
    have h := RingHom.mem_ker.mp (hk hf)
    rwa [map_pow, pow_eq_zero_iff (by decide : 27 ≠ 0)] at h
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11⟩ := hc
  simpa only [Eleven, map_sub, map_mul, map_add, map_pow, atP_X]
    using And.intro (hv q1) (And.intro (hv q2) (And.intro (hv q3) (And.intro (hv q4) (And.intro (hv q5) (And.intro (hv q6) (And.intro (hv q7) (And.intro (hv q8) (And.intro (hv q9) (And.intro (hv q10) (hv q11))))))))))

theorem Ordinary.at_unit_r (h : Ordinary R p) (hc : ChartChecks R) (hr : p 2 = 1) :
    LineOrPoint (p 0) (p 1) (p 4) (p 5) (p 6) := by
  have hd : p 3 = p 6 ^ 2 - p 4 ^ 2 - p 4 - 1 := by
    have he := h.four
    rw [hr] at he
    linear_combination he
  have hi := h.six
  apply eleven_locus
  refine hc.radical.eleven (h.into_ker ?_)
  intro j
  fin_cases j <;> simp [rChart, hr, hd, hi]


theorem Ordinary.at_nonzero_r (h : Ordinary R p) (hh : OrdinaryHomogeneous R)
    (hc : ChartChecks R) (hr : p 2 ≠ 0) : Stratum2 p ∨ Isolated p := by
  have hd : p 3 = p 6 ^ 2 / p 2 ^ 2 - p 4 ^ 2 / p 2 ^ 2 - p 4 - p 2 ^ 2 := by
    field_simp
    linear_combination h.four
  have he := (h.rescale hh (p 2)⁻¹).at_unit_r hc (by
    change (p 2)⁻¹ ^ 1 * p 2 = 1
    rw [pow_one, inv_mul_cancel₀ hr])
  change LineOrPoint ((p 2)⁻¹ ^ 1 * p 0) ((p 2)⁻¹ ^ 1 * p 1) ((p 2)⁻¹ ^ 2 * p 4)
    ((p 2)⁻¹ ^ 2 * p 5) ((p 2)⁻¹ ^ 2 * p 6) at he
  simp only [pow_one, inv_pow, inv_mul_eq_div] at he
  rcases he with ⟨ha,hb,he,hg⟩ | ⟨j,hj⟩
  · left
    have hb' : p 1 = 0 := (div_eq_zero_iff.mp hb).resolve_right hr
    have he' : p 4 = 0 := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ hr)
    have hg' : p 5 = 0 := (div_eq_zero_iff.mp hg).resolve_right (pow_ne_zero _ hr)
    have ha' : p 6 = p 0 * p 2 := by
      field_simp at ha
      exact ha.symm
    refine ⟨hr,hb',he',hg',?_,ha',?_⟩
    · simp [h.six, hb', he']
    · rw [hd,ha',he']
      simp [mul_pow,hr]
  exact .inr ⟨hr,j,hj,hd,h.six⟩

theorem Ordinary.map {L : Type*} [Field L] [CharP L 3]
    (h : Ordinary R p) (φ : K →+* L) : Ordinary R (φ ∘ p) := by
  intro n hn h18
  have he := congrArg φ (h n hn h18)
  rw [atP, map_eval₂Hom, map_zero, Subsingleton.elim (φ.comp (Residue.embed K))
    (Residue.embed L)] at he
  exact he

/-- The coordinate hyperplane r=0 uses no radical calculations. -/
theorem Ordinary.at_zero (h : Ordinary R p) (hh : OrdinaryHomogeneous R)
    (hc : ZeroChartChecks R) (hr : p 2 = 0) : Stratum1 p := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hφ := (h.map φ).at_zero_r hh hc (by simp [hr])
  simpa only [Stratum1, Function.comp_apply, map_eq_zero_iff φ φ.injective] using hφ

/-- Classification over any residue field. A quadratic root in the
algebraic closure is used only in the proof for the r=b=0 chart. -/
theorem Ordinary.classify (h : Ordinary R p) (hh : OrdinaryHomogeneous R)
    (hc : ChartChecks R) : Stratum1 p ∨ Stratum2 p ∨ Isolated p := by
  by_cases hr : p 2 = 0
  · exact .inl (h.at_zero hh hc.zero hr)
  exact .inr (h.at_nonzero_r hh hc hr)

end Turns.Reversal.Poles
