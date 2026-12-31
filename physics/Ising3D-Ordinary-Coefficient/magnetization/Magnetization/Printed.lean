import Magnetization.CertificateTangents

/-!
# The printed tangent margins of Section 5

The supporting lines themselves are defined in `CertificateConvex`. To
certify the floors we enclose both sides of each comparison. Subtracting
angles before applying the alternating bounds keeps the argument of
arctangent small. Each square-root enclosure is verified by squaring.
-/

open Real Finset
noncomputable section
namespace Magnetization.Certificate.Tangents

private theorem base_bounds {p a b : ℝ} (l u : ℝ) (n : ℕ)
    (hl : 0 ≤ l) (hu : u < 1) (hu₀ : 0 ≤ u)
    (hlo : l^2 ≤ 2*p^2 / (1+p^2)) (hhi : 2*p^2 / (1+p^2) ≤ u^2)
    (ha : a ≤ ∑ i ∈ range n, l ^ (2*i+1) / (2*i+1))
    (hb : (∑ i ∈ range n, u ^ (2*i+1) / (2*i+1)) + u^(2*n+1) / (1-u^2) ≤ b) :
    artanh (√(2*p^2 / (1+p^2))) ∈ Set.Icc a b := by
  have hl' := (le_sqrt hl (by positivity)).mpr hlo
  have hu' := sqrt_le_iff.mpr ⟨hu₀,hhi⟩
  have h1 := hu'.trans_lt hu
  exact ⟨ha.trans ((sum_range_le_artanh hl (hl'.trans_lt h1) n).trans
    (artanh_le_artanh (by linarith) h1 hl')),
    (artanh_le_artanh (by linarith [sqrt_nonneg (2*p^2 / (1+p^2))]) hu hu').trans
      ((artanh_le_sum_range_add hu₀ hu n).trans hb)⟩

private theorem base80 :
    artanh (√(2*(0.80:ℝ)^2 / (1+0.80^2))) ∈ Set.Icc 1.3912800 1.3912803 := by
  apply base_bounds 0.8834522085 0.8834522086 72 <;> norm_num [sum_range_succ]

private theorem base00 :
    artanh (√(2*(0:ℝ)^2 / (1+0^2))) ∈ Set.Icc 0 0 := by
  norm_num

private theorem base28 :
    artanh (√(2*(0.28:ℝ)^2 / (1+0.28^2))) ∈ Set.Icc 0.4015965 0.4015968 := by
  apply base_bounds 0.3813142974 0.3813142975 11 <;> norm_num [sum_range_succ]

private theorem base42 :
    artanh (√(2*(0.42:ℝ)^2 / (1+0.42^2))) ∈ Set.Icc 0.6149888 0.6149891 := by
  apply base_bounds 0.5476294311 0.5476294312 16 <;> norm_num [sum_range_succ]

private theorem base56 :
    artanh (√(2*(0.56:ℝ)^2 / (1+0.56^2))) ∈ Set.Icc 0.8498468 0.8498471 := by
  apply base_bounds 0.6909895109 0.6909895110 24 <;> norm_num [sum_range_succ]

private theorem base68 :
    artanh (√(2*(0.68:ℝ)^2 / (1+0.68^2))) ∈ Set.Icc 1.0854907 1.0854910 := by
  apply base_bounds 0.7952264585 0.7952264586 39 <;> norm_num [sum_range_succ]

private def poly (x : ℝ) := x - x^3/3 + x^5/5 - x^7/7 + x^9/9

private def lo (x : ℝ) := if 0 ≤ x then poly x - x^11/11 else poly x
private def hi (x : ℝ) := if 0 ≤ x then poly x else poly x - x^11/11

private theorem angle_enclosure (x : ℝ) : arctan x ∈ Set.Icc (lo x) (hi x) := by
  have hp (y : ℝ) : HasDerivAt poly (1-y^2+y^4-y^6+y^8) y := by
    have h := hasDerivAt_id' y
    convert ((((h.sub ((h.pow 3).div_const 3)).add ((h.pow 5).div_const 5)).sub
      ((h.pow 7).div_const 7)).add ((h.pow 9).div_const 9)) using 1
    · rfl
    ring
  have hf (y : ℝ) : HasDerivAt (fun t => poly t - arctan t) (y^10/(1+y^2)) y := by
    convert (hp y).sub (hasDerivAt_arctan y) using 1
    field_simp
    ring
  have hg (y : ℝ) : HasDerivAt (fun t => arctan t - (poly t - t^11/11)) (y^12/(1+y^2)) y := by
    convert (hasDerivAt_arctan y).sub ((hp y).sub (((hasDerivAt_id' y).pow 11).div_const 11)) using 1
    field_simp
    ring
  have h₁ : Monotone (fun t => poly t - arctan t) :=
    monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt) fun y => by
      rw [(hf y).deriv]
      positivity
  have h₂ : Monotone (fun t => arctan t - (poly t - t^11/11)) :=
    monotone_of_deriv_nonneg (fun y => (hg y).differentiableAt) fun y => by
      rw [(hg y).deriv]
      positivity
  have hz : poly 0 = 0 := by norm_num [poly]
  simp only [lo, hi, Set.mem_Icc]
  split
  · have h := h₁ ‹0 ≤ x›
    have h' := h₂ ‹0 ≤ x›
    simp [hz] at h h'
    constructor <;> linarith
  · have hx : x ≤ 0 := by linarith
    have h := h₁ hx
    have h' := h₂ hx
    simp [hz] at h h'
    constructor <;> linarith

/-- The unscaled endpoint error for the height `H` at parameter `b`. -/
def margin (p b H : ℝ) := tangent p (2 * arctan b) - H

private def lower (p b H a s t : ℝ) : ℝ :=
  let d := lo ((b-p)/(1+b*p))
  0.99 * (2*a + (if 0 ≤ d then s else t) / (1-p^2) * (2*d)) - H

private def upper (p b H a s t : ℝ) : ℝ :=
  let d := hi ((b-p)/(1+b*p))
  0.99 * (2*a + (if 0 ≤ d then t else s) / (1-p^2) * (2*d)) - H

private theorem margin_bounds {p b H a c : ℝ}
    (hA : artanh (√(2*p^2 / (1+p^2))) ∈ Set.Icc a c) (s t : ℝ)
    (hp : 0 ≤ p) (hp' : p^2 < 1) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s^2 ≤ 2*(1+p^2)) (ht' : 2*(1+p^2) ≤ t^2) :
    margin p b H ∈ Set.Icc (lower p b H a s t) (upper p b H c s t) := by
  let d := (b-p)/(1+b*p)
  have hang : (2*arctan b - 2*arctan p) = 2 * arctan d := by
    have hadd := Real.arctan_add (x := b) (y := -p) (by nlinarith)
    rw [arctan_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg] at hadd
    rw [← mul_sub, hadd]
  have hd := angle_enclosure d
  have hn := (sub_pos.mpr hp').le
  have hsm := div_le_div_of_nonneg_right ((le_sqrt hs (by positivity)).mpr hs') hn
  have htm := div_le_div_of_nonneg_right (sqrt_le_iff.mpr ⟨ht,ht'⟩) hn
  have hpos := div_nonneg (sqrt_nonneg (2*(1+p^2))) hn
  simp only [Set.mem_Icc, margin, tangent, hang, lower, upper]
  constructor
  · refine sub_le_sub ?_ le_rfl
    refine mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hA.1 (by norm_num)) ?_) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd.1 (by norm_num : (0:ℝ) ≤ 2)) hpos)
    split
    · exact mul_le_mul_of_nonneg_right hsm (mul_nonneg (by norm_num) ‹_›)
    · exact mul_le_mul_of_nonpos_right htm (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))
  · refine sub_le_sub ?_ le_rfl
    refine mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hA.2 (by norm_num)) ?_) (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd.2 (by norm_num : (0:ℝ) ≤ 2)) hpos) ?_
    split
    · exact mul_le_mul_of_nonneg_right htm (mul_nonneg (by norm_num) ‹_›)
    · exact mul_le_mul_of_nonpos_right hsm (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith))

/-- The endpoint margins in order, left then right on each of the six lines. -/
def tableMargins : List ℝ :=
  [margin 0 0 0,              margin 0 0.20 0.5525,
   margin 0.28 0.20 0.5525,  margin 0.28 0.35 0.987,
   margin 0.42 0.35 0.987,   margin 0.42 0.50 1.457,
   margin 0.56 0.50 1.457,   margin 0.56 0.65 1.987,
   margin 0.68 0.65 1.987,   margin 0.68 0.80 2.610,
   margin 0.80 0.80 2.610,   margin 0.80 1 3.310]

private theorem bracket {x l u a b : ℝ} (h : x ∈ Set.Icc l u) (hl : a < l) (hu : u < b) :
    x ∈ Set.Ioo a b := ⟨hl.trans_le h.1, h.2.trans_lt hu⟩

private theorem first_right : margin 0 0.20 0.5525 ∈ Set.Ioo 0.0002357 0.0002358 := by
  refine bracket (margin_bounds base00 1.41421356 1.41421357 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
    norm_num [lower, upper, lo, hi, poly]

private theorem floor_test {x l u : ℝ} {m : ℤ}
    (h : x ∈ Set.Icc l u) (hl : m ≤ 10^4*l) (hu : 10^4*u < (m:ℝ)+1) :
    ⌊10^4*x⌋ = m :=
  Int.floor_eq_iff.mpr
    ⟨hl.trans (mul_le_mul_of_nonneg_left h.1 (by norm_num)),
      (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 10^4)).trans_lt hu⟩

/-- Both columns of the Section 5 tangent table, read across each row. -/
theorem scaled_tangent_margins :
    tableMargins.map (fun x => ⌊10^4*x⌋) = [0,2,40,90,59,41,66,37,312,278,1447,5469] := by
  simp only [tableMargins, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [margin, tangent]
  · exact Int.floor_eq_iff.mpr (by
      norm_num
      constructor <;> linarith [first_right.1, first_right.2])
  · refine floor_test (margin_bounds base28 1.46860478 1.46860479 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base28 1.46860478 1.46860479 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base42 1.53388395 1.53388396 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base42 1.53388395 1.53388396 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base56 1.62086396 1.62086397 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base56 1.62086396 1.62086397 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base68 1.71020466 1.71020467 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base68 1.71020466 1.71020467 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base80 1.81107702 1.81107703 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]
  · refine floor_test (margin_bounds base80 1.81107702 1.81107703 ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ <;>
      norm_num [lower, upper, lo, hi, poly]

/-- The first endpoint is zero and the next endpoint is the smallest
strictly positive margin, within the printed rational bracket. -/
theorem least_tangent_margin :
    margin 0 0 0 = 0 ∧
    IsLeast {x : ℝ | x ∈ tableMargins ∧ 0 < x} (margin 0 0.20 0.5525) ∧
    margin 0 0.20 0.5525 ∈ Set.Ioo 0.0002357 0.0002358 := by
  have h0 : margin 0 0 0 = 0 := by norm_num [margin, tangent]
  refine ⟨h0, ⟨⟨by simp [tableMargins], by linarith [first_right.1]⟩, ?_⟩, first_right⟩
  intro x hx
  obtain ⟨h, hx⟩ := hx
  change x ∈ margin 0 0 0 :: margin 0 0.20 0.5525 :: tableMargins.drop 2 at h
  rcases List.mem_cons.mp h with rfl | h
  · exact False.elim ((ne_of_gt hx) h0)
  rcases List.mem_cons.mp h with rfl | h
  · exact le_rfl
  have hm := List.mem_map_of_mem (f := fun y : ℝ => ⌊10^4*y⌋) h
  rw [List.map_drop, scaled_tangent_margins] at hm
  have hn : (37 : ℤ) ≤ ⌊10^4*x⌋ := by
    norm_num at hm ⊢
    omega
  have hh : (37 : ℝ) ≤ 10^4*x := by exact_mod_cast Int.le_floor.mp hn
  linarith [first_right.2]

end Magnetization.Certificate.Tangents
