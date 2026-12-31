import Turns.ReciprocalCharts
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.ComputeDegree

/-!
# Conditional sharpness of the two reciprocal obstructions

The hypotheses are univariate checks on residual resultants. We verify all
leading coefficients needed for specialization and characterize the surviving
ratios as the roots of the residual polynomial, with no multiplicities.
-/

noncomputable section

namespace Turns.Reciprocal.Chart

open Polynomial

theorem K_ne_zero : K ≠ 0 := by
  intro he
  have := congrArg (eval (0:ℂ)) he
  norm_num [K] at this

private theorem top_of {p : ℂ[X][X]} {k : ℕ} {b : ℂ[X]}
    (ht : p.natDegree ≤ k ∧ p.coeff k = b) (hb : b ≠ 0) :
    p.natDegree = k ∧ p.leadingCoeff = b := by
  have h := natDegree_eq_of_le_of_coeff_ne_zero ht.1 (ht.2 ▸ hb)
  exact ⟨h, by rw [← coeff_natDegree, h, ht.2]⟩

set_option maxHeartbeats 600000 in
theorem top_h6 : plane.h6.natDegree = 2 ∧ plane.h6.leadingCoeff = 12*K := by
  apply top_of _ (mul_ne_zero (by norm_num) K_ne_zero)
  simp only [plane, traces]
  constructor <;> compute_degree <;> simp [K]
  ring

set_option maxHeartbeats 600000 in
theorem top_G8 : plane.G8.natDegree = 4 ∧ plane.G8.leadingCoeff = -6384*K^2 := by
  apply top_of _ (mul_ne_zero (by norm_num) (pow_ne_zero _ K_ne_zero))
  simp only [G8, plane, traces]
  constructor <;> compute_degree <;> simp [K]
  ring

set_option maxHeartbeats 1000000 in
theorem top_G10 : plane.G10.natDegree = 6 ∧ plane.G10.leadingCoeff = -1999360*K^3 := by
  apply top_of _ (mul_ne_zero (by norm_num) (pow_ne_zero _ K_ne_zero))
  simp only [G10, plane, traces]
  constructor <;> compute_degree <;> simp [K]
  ring

set_option maxHeartbeats 600000 in
theorem top_U : plane.U.natDegree = 4 ∧ plane.U.leadingCoeff = 576*K^2 := by
  apply top_of _ (mul_ne_zero (by norm_num) (pow_ne_zero _ K_ne_zero))
  simp only [U, plane, traces]
  constructor <;> compute_degree <;> simp [K]
  ring

/-- A vanishing resultant lifts to a finite common root when both leading
coefficients stay nonzero. -/
theorem lift_common_root {f g : ℂ[X][X]} {y : ℂ}
    (hf : eval y f.leadingCoeff ≠ 0) (hg : eval y g.leadingCoeff ≠ 0)
    (h : eval y (f.resultant g) = 0) :
    ∃ x, value x y f = 0 ∧ value x y g = 0 := by
  classical
  let φ := evalRingHom y
  have hr : (f.map φ).resultant (g.map φ) = 0 := by
    rw [natDegree_map_of_leadingCoeff_ne_zero φ hf,
      natDegree_map_of_leadingCoeff_ne_zero φ hg, resultant_map_map]
    exact h
  have hd : (EuclideanDomain.gcd (f.map φ) (g.map φ)).degree ≠ 0 := by
    rw [Ne, ← isUnit_iff_degree_eq_zero, EuclideanDomain.gcd_isUnit_iff]
    exact (resultant_eq_zero_iff.mp hr).2
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨x, ?_, ?_⟩
  · change eval₂ φ x f = 0
    rw [eval₂_eq_eval_map]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hx
  · change eval₂ φ x g = 0
    rw [eval₂_eq_eval_map]
    exact eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hx

/-- The residual factor has no repeated roots or roots at forbidden points. -/
structure Residual (g : ℂ[X][X]) (m count : ℕ) (r : ℂ[X]) : Prop where
  factor : plane.G8.resultant g = K^m * r
  degree : r.natDegree = count
  squarefree : Squarefree r
  good : IsCoprime r (K * plane.h6.resultant plane.h8)

/-- Existence of a valid common zero above the ratio y. -/
def Admissible (g : ℂ[X][X]) (y : ℂ) : Prop :=
  ∃ x, (plane.specialize x y).h4 ≠ 0 ∧ (plane.specialize x y).h6 ≠ 0 ∧
    (plane.specialize x y).G8 = 0 ∧ value x y g = 0

variable {g : ℂ[X][X]} {m count : ℕ} {r : ℂ[X]} {y : ℂ}

private theorem quartic (x y : ℂ) :
    (plane.specialize x y).h4 = 4 * eval y K := by
  change eval₂ (evalRingHom y) x plane.h4 = _
  rw [plane_h4, eval₂_C]
  change eval y (4*K) = _
  rw [eval_mul, eval_ofNat]

theorem Residual.root_iff (hr : Residual g m count r)
    (hl : ∀ y, eval y K ≠ 0 → eval y g.leadingCoeff ≠ 0) :
    r.IsRoot y ↔ Admissible g y := by
  change eval y r = 0 ↔ _
  constructor
  · intro hy
    have good := hr.good.map (evalRingHom y)
    change IsCoprime (eval y r) (eval y (K * plane.h6.resultant plane.h8)) at good
    rw [hy, eval_mul, isCoprime_zero_left] at good
    obtain ⟨hK, hres⟩ := mul_ne_zero_iff.mp good.ne_zero
    have h8 : eval y plane.G8.leadingCoeff ≠ 0 := by
      rw [top_G8.2, eval_mul, eval_neg, eval_ofNat, eval_pow]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hK)
    have he : eval y (plane.G8.resultant g) = 0 := by
      rw [hr.factor, eval_mul, hy, mul_zero]
    obtain ⟨x, hx, hx'⟩ := lift_common_root h8 (hl y hK) he
    have hp : (plane.specialize x y).h4 ≠ 0 := by
      rw [quartic]
      exact mul_ne_zero (by norm_num) hK
    have ha : (plane.specialize x y).G8 = 0 := by
      simpa [G8, specialize, map_ofNat] using hx
    refine ⟨x, hp, ?_, ha, hx'⟩
    intro hq
    apply hres
    apply resultant_vanishes (x := x) (by rw [top_h6.1]; decide) hq
    unfold G8 at ha
    rw [hq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by norm_num) hp)
  · rintro ⟨x, hp, _, h8, hg⟩
    have hx : value x y plane.G8 = 0 := by
      simpa [G8, specialize, map_ofNat] using h8
    have he := resultant_vanishes plane_degree hx hg
    rw [hr.factor, eval_mul, eval_pow] at he
    rw [quartic] at hp
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero m (mul_ne_zero_iff.mp hp).2)

theorem Residual.count_ratios (hr : Residual g m count r)
    (hl : ∀ y, eval y K ≠ 0 → eval y g.leadingCoeff ≠ 0) :
    ∃ s : Finset ℂ, s.card = count ∧ ∀ y, y ∈ s ↔ Admissible g y := by
  classical
  refine ⟨r.roots.toFinset, ?_, fun y => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup
      (nodup_roots (PerfectField.separable_iff_squarefree.mpr hr.squarefree)),
      ← (IsAlgClosed.splits r).natDegree_eq_card_roots, hr.degree]
  · rw [Multiset.mem_toFinset, mem_roots hr.squarefree.ne_zero, hr.root_iff hl]

/-- A ratio `c/b` realized by actual weights, before normalization. -/
def Realizes (y l : ℂ) (n : ℕ) : Prop :=
  ∃ a b c : ℂ, b ≠ 0 ∧ c/b = y ∧ (traces a b c).Matches 1 l n

theorem realizes_iff {l : ℂ} {n : ℕ} :
    Realizes y l n ↔ ∃ x ρ, (plane.specialize x y).Matches ρ l n := by
  constructor
  · rintro ⟨a,b,c,hb,rfl,hm⟩
    refine ⟨a/b,b,?_⟩
    rw [specialize_plane, ← scale_matches, ← traces_scale,
        mul_div_cancel₀ a hb, mul_one, mul_div_cancel₀ c hb]
    exact hm
  · rintro ⟨x,t,hm⟩
    have ht : t ≠ 0 := by
      intro he
      have h4 := hm.1
      simp [he] at h4
    refine ⟨t*x,t,t*y,ht, mul_div_cancel_left₀ _ ht, ?_⟩
    rw [specialize_plane, ← scale_matches, ← traces_scale, mul_one] at hm
    exact hm

theorem free_iff : (∃ l, Realizes y l 10) ↔ Admissible plane.G10 y := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨x,t,ht⟩ := realizes_iff.mp hl
    obtain ⟨p,q,h8,h10,_⟩ := (matches_iff.mp ht).1
    refine ⟨x,p,q,h8,?_⟩
    simpa [specialize, G10, map_ofNat] using h10 le_rfl
  · rintro ⟨x,p,q,h8,h10⟩
    have hr : (plane.specialize x y).Reduced 10 := by
      refine ⟨p,q,h8,fun _ => ?_, fun he => False.elim ((by decide : ¬ 12 ≤ 10) he)⟩
      simpa [specialize, G10, map_ofNat] using h10
    obtain ⟨t,l,ht⟩ := exists_match_iff.mpr hr
    exact ⟨l, realizes_iff.mpr ⟨x,t,ht⟩⟩

theorem quarter_iff : Realizes y (1/4) 8 ↔ Admissible plane.U y := by
  constructor
  · intro hl
    obtain ⟨x,t,ht⟩ := realizes_iff.mp hl
    obtain ⟨⟨p,q,h8,_,_⟩,hu⟩ := exists_quarter_match_iff.mp ⟨t,ht⟩
    refine ⟨x,p,q,h8,?_⟩
    simpa [specialize, U, map_ofNat] using hu
  · rintro ⟨x,p,q,h8,hu⟩
    apply realizes_iff.mpr
    refine ⟨x, exists_quarter_match_iff.mpr ⟨⟨p,q,h8,?_,?_⟩,?_⟩⟩
    · exact fun he => False.elim ((by decide : ¬ 10 ≤ 8) he)
    · exact fun he => False.elim ((by decide : ¬ 12 ≤ 8) he)
    · simpa [specialize, U, map_ofNat] using hu

/-- The count includes each distinct ratio once, even if several straight
weights yield a solution. -/
theorem seventy_two_ratios (hr : Residual plane.G10 12 72 r) :
    ∃ s : Finset ℂ, s.card = 72 ∧ ∀ y, y ∈ s ↔ ∃ l, Realizes y l 10 := by
  simp only [free_iff]
  apply hr.count_ratios
  intro y hy
  rw [top_G10.2, eval_mul, eval_neg, eval_ofNat, eval_pow]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hy)

theorem forty_eight_ratios (hr : Residual plane.U 8 48 r) :
    ∃ s : Finset ℂ, s.card = 48 ∧ ∀ y, y ∈ s ↔ Realizes y (1/4) 8 := by
  simp only [quarter_iff]
  apply hr.count_ratios
  intro y hy
  rw [top_U.2, eval_mul, eval_ofNat, eval_pow]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hy)

/-! ## Exceptional ratios without any resultant hypotheses -/

private theorem equal_excluded (x : ℂ) (h8 : (traces x 1 1).G8 = 0)
    (hh : (traces x 1 1).G10 = 0 ∨ (traces x 1 1).U = 0) : False := by
  rcases hh with h10 | hu
  · have e :
        (-1950003312359644417807360*x^5 - 4171010493739531528408960*x^4 -
          35306203133431319320450560*x^3 - 4950999980063921792145280*x^2 -
          98079157454618336527224320*x - 20751862443090951543986560) * (traces x 1 1).G8 +
        (-1556600755504757767896*x^3 - 3329531824187886283281*x^2 -
          18757881687625660508028*x + 34186591325574749512376) * (traces x 1 1).G10 =
        1138473077444322037743427137699840 := by
      simp only [G8, G10, traces]
      ring
    rw [h8, h10] at e
    norm_num at e
  · have e : (-18936*x^3 - 43668*x^2 - 298608*x - 753864) * (traces x 1 1).G8 +
        (-209874*x^3 - 483987*x^2 - 2800404*x + 965546) * (traces x 1 1).U =
        5670005637120 := by
      simp only [G8, U, traces]
      ring
    rw [h8, hu] at e
    norm_num at e

private theorem opposite_excluded (x : ℂ) (h8 : (traces x 1 (-1)).G8 = 0)
    (hh : (traces x 1 (-1)).G10 = 0 ∨ (traces x 1 (-1)).U = 0) : False := by
  rcases hh with h10 | hu
  · have e : (-61626773120*x^4 + 2772087176320*x^2 - 8506421095040) * (traces x 1 (-1)).G8 +
        (2051568166 - 49193907*x^2) * (traces x 1 (-1)).G10 =
        11181604390216663040 := by
      simp only [G8, G10, traces]
      ring
    rw [h8, h10] at e
    norm_num at e
  · have e : (-12*x^2 - 296) * (traces x 1 (-1)).G8 +
        (-133*x^2 - 2958) * (traces x 1 (-1)).U = 2283798528 := by
      simp only [G8, U, traces]
      ring
    rw [h8, hu] at e
    norm_num at e

private theorem axis_impossible {x t l : ℂ} {n : ℕ} (hm : (axis x).Matches t l n)
    (hn : 10 ≤ n ∨ l = 1/4) : False := by
  rcases hn with hn | rfl
  · exact axis_excluded x t l hn hm
  · exact axis_quarter_excluded x t hm

/-- Regardless of the straight weight, both pure turns and both choices
`b = ±c` already fail through order ten (eight at multiplier `1/4`). -/
theorem necessary_turn_weights {a b c l : ℂ} {n : ℕ} (hm : (traces a b c).Matches 1 l n)
    (hn : 10 ≤ n ∨ l = 1/4) : b ≠ 0 ∧ c ≠ 0 ∧ c ≠ b ∧ c ≠ -b := by
  have h4 : -l * (4 * (b^4 - 6*b^2*c^2 + c^4)) = 1 := by
    simpa only [one_pow, mul_one, traces] using hm.1
  obtain ⟨t,x,ht,rfl,hbc⟩ := cover (a := a) h4
  rcases hbc with ⟨rfl,y,rfl⟩ | ⟨rfl,rfl⟩
  · have he : (traces x 1 y).Matches b l n := by
      rw [← scale_matches, ← traces_scale, mul_one]
      exact hm
    obtain ⟨_,_,h8,h10,_⟩ := (matches_iff.mp he).1
    have hh : (traces x 1 y).G10 = 0 ∨ (traces x 1 y).U = 0 := by
      rcases hn with hn | rfl
      · exact Or.inl (h10 hn)
      · exact Or.inr (exists_quarter_match_iff.mp ⟨b,he⟩).2
    refine ⟨ht, mul_ne_zero ht ?_, fun h => ?_, fun h => ?_⟩
    · intro hy
      subst y
      have e : traces x 1 0 = axis x := by
        simp [traces, axis]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      rw [e] at he
      exact axis_impossible he hn
    · have hy : y = 1 := mul_left_cancel₀ ht (h.trans (mul_one b).symm)
      subst y
      exact equal_excluded x h8 hh
    · have hy : y = -1 := mul_left_cancel₀ ht (h.trans (mul_neg_one b).symm)
      subst y
      exact opposite_excluded x h8 hh
  · have he : (axis x).Matches c l n := by
      rw [← traces_axis, ← scale_matches, ← traces_scale, mul_zero, mul_one]
      exact hm
    exact False.elim (axis_impossible he hn)

end Turns.Reciprocal.Chart
