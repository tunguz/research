import Magnetization.PairLimit

/-!
# Ordinary coefficients of the separating arrays (Appendix B)

The ratios in the perturbation grow by at least a factor of two for the
first ⌊m/4⌋ steps. This finite estimate replaces both Stirling comparisons
in the paper, including the suppression of the Bernstein coefficients.
-/

open Filter Finset
noncomputable section
namespace Magnetization.Separation

def ratio (m i : ℕ) : ℝ :=
  ((4*m).choose i : ℝ) / multiplicity (4*m) (m+i)

def amplitude (m : ℕ) : ℝ :=
  ⌊central (4*m) / (10 * ratio m m)⌋₊

def perturb (m k : ℕ) : ℝ :=
  if m ≤ k then amplitude m * (-1)^(k-m) * ((4*m).choose (k-m) : ℝ) else 0

theorem ratio_nonneg (m i : ℕ) : 0 ≤ ratio m i := by
  unfold ratio multiplicity
  positivity

theorem peak_pos {m : ℕ} (hm : 0 < m) : 0 < ratio m m :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (multiplicity_pos (by omega) _)

theorem peak_le_one {m : ℕ} (hm : 0 < m) : ratio m m ≤ 1 := by
  rw [ratio, div_le_one (multiplicity_pos (by omega) _), multiplicity, Nat.cast_le]
  refine (Nat.choose_le_middle m (4*m)).trans ?_
  rw [show 4*m/2 = m+m by omega]
  exact Nat.choose_le_choose _ (by omega)

theorem mult_step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((n:ℝ)+k) * multiplicity n k = multiplicity n (k+1) * (k+1 : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (n+k-1) k
  rw [show n+k-1+1 = n+k by omega] at h
  rw [multiplicity, multiplicity, show n+(k+1)-1 = n+k by omega]
  exact_mod_cast h

private theorem ratio_step {m i : ℕ} (hm : 0 < m) (hi : i < 4*m) :
    ratio m (i+1) * (((i:ℝ)+1)*(5*m+i)) =
      ratio m i * ((4*(m:ℝ)-i)*(m+i+1)) := by
  have h1 : ((4*m).choose (i+1) : ℝ) * (i+1) =
      ((4*m).choose i : ℝ) * (4*(m:ℝ)-i) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (4*m) i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi.le] at h
    push_cast at h
    exact h
  have h2 := mult_step (show 0 < 4*m by omega) (m+i)
  push_cast at h2
  have hd := multiplicity_pos (show 0 < 4*m by omega) (m+i)
  have he := multiplicity_pos (show 0 < 4*m by omega) (m+i+1)
  rw [ratio, ratio, ← Nat.add_assoc]
  field_simp
  linear_combination ((5*(m:ℝ)+i) * multiplicity (4*m) (m+i)) * h1 +
    (((4*m).choose i : ℝ)*(4*(m:ℝ)-i)) * h2

private theorem up {m i : ℕ} (hi : i < m) : ratio m i ≤ ratio m (i+1) := by
  have h : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have hm : 0 < m := by omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i+1)*(5*m+i) by positivity)
  rw [ratio_step hm (by omega)]
  apply mul_le_mul_of_nonneg_left _ (ratio_nonneg _ _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4*(m:ℝ)+2*i+1 by positivity)]

private theorem down {m i : ℕ} (hm : 0 < m) (hi : m ≤ i) (hi' : i < 4*m) :
    ratio m (i+1) ≤ ratio m i := by
  have h : (m:ℝ) ≤ i := by exact_mod_cast hi
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i+1)*(5*m+i) by positivity)
  rw [ratio_step hm hi']
  apply mul_le_mul_of_nonneg_left _ (ratio_nonneg _ _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4*(m:ℝ)+2*i+1 by positivity)]

private theorem double_step {m i : ℕ} (hi : 4*(i+1) ≤ m) :
    2 * ratio m i ≤ ratio m (i+1) := by
  have h : 4*((i:ℝ)+1) ≤ m := by exact_mod_cast hi
  have hm : 0 < m := by omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i+1)*(5*m+i) by positivity)
  rw [ratio_step hm (by omega), mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ratio_nonneg _ _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*(m:ℝ)+3*i by positivity)]

theorem max_ratio {m : ℕ} (hm : 0 < m) (i : ℕ) : ratio m i ≤ ratio m m := by
  rcases le_total i m with hi | hi
  · induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (up hi).trans ih
  · induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      by_cases h : i < 4*m
      · exact (down hm hi h).trans ih
      · simpa [ratio, Nat.choose_eq_zero_of_lt (show 4*m < i+1 by omega)] using
          (ratio_nonneg m m)

private theorem peak_growth {m : ℕ} (hm : 0 < m) :
    (2:ℝ)^(m/4) ≤ ratio m m * multiplicity (4*m) m := by
  have h (i : ℕ) (hi : 4*i ≤ m) : (2:ℝ)^i ≤ ratio m i * multiplicity (4*m) m := by
    induction i with
    | zero =>
      have hd := multiplicity_pos (show 0 < 4*m by omega) m
      simp [ratio, hd.ne']
    | succ i ih =>
      rw [pow_succ']
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (double_step hi) (multiplicity_pos (by omega) _).le
  refine (h (m/4) (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_right (max_ratio hm _) (multiplicity_pos (by omega) _).le

theorem amplitude_nonneg (m : ℕ) : 0 ≤ amplitude m := Nat.cast_nonneg _

private theorem amplitude_le {m : ℕ} (hm : 0 < m) :
    amplitude m * ratio m m ≤ central (4*m) / 10 := by
  have hc := central_pos (4*m)
  have hr := peak_pos hm
  have h := (le_div_iff₀ (by positivity : 0 < 10 * ratio m m)).mp
    (show amplitude m ≤ central (4*m)/(10*ratio m m) from Nat.floor_le (by positivity))
  linarith

theorem amplitude_small {m : ℕ} (hm : 0 < m) :
    amplitude m ≤ central (4*m) * multiplicity (4*m) m * ((1/2:ℝ)^(m/4) / 10) := by
  have hd := multiplicity_pos (show 0 < 4*m by omega) m
  have ha := mul_le_mul_of_nonneg_left (peak_growth hm) (amplitude_nonneg m)
  have hb := mul_le_mul_of_nonneg_right (amplitude_le hm) hd.le
  rw [div_pow, one_pow]
  field_simp
  linarith

theorem perturb_bound {m : ℕ} (hm : 0 < m) (k : ℕ) :
    |perturb m k| ≤ central (4*m) * multiplicity (4*m) k / 10 := by
  have hc := central_pos (4*m)
  have hd := multiplicity_pos (show 0 < 4*m by omega) k
  unfold perturb
  split_ifs with h
  · have h' := (mul_le_mul_of_nonneg_left (max_ratio hm (k-m)) (amplitude_nonneg m)).trans
      (amplitude_le hm)
    rw [ratio, Nat.add_sub_of_le h, ← mul_div_assoc, div_le_iff₀ hd] at h'
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (amplitude_nonneg m), Nat.abs_cast]
    linarith
  · rw [abs_zero]
    positivity

def profile (n k : ℕ) : ℝ := min 1 ((2*(n:ℝ)+1-k)/(2*n-1))

def v (n k : ℕ) : ℝ := ⌊central n * profile n k⌋₊

def base (n k : ℕ) : ℝ := multiplicity n k * v n k

def F (y : ℝ) : ℝ := max 0 (1 - y/(2*(1-min y (2/3))))

theorem F_continuous : Continuous F := by
  unfold F
  have h : ∀ x : ℝ, 2*(1-min x (2/3)) ≠ 0 :=
    fun x ↦ by linarith [min_le_right x (2/3:ℝ)]
  fun_prop (disch := exact h _)

theorem F_hot (x : ℝ) (hx : 2/3 ≤ x) : F x = 0 := by
  rw [F, min_eq_right hx, max_eq_left]
  rw [sub_nonpos, le_div_iff₀ (by norm_num)]
  linarith

theorem F_node {n : ℕ} (hn : 0 < n) (k : ℕ) :
    F (node n k) = max 0 (1 - (k:ℝ)/(2*n)) := by
  have hd : 0 < (n:ℝ)+k := by positivity
  have hp : 0 < (n:ℝ) := by positivity
  by_cases hk : k ≤ 2*n
  · have he : node n k ≤ 2/3 := by
      rw [node, div_le_iff₀ hd]
      linarith [show (k:ℝ) ≤ 2*n by exact_mod_cast hk]
    rw [F, min_eq_left he]
    congr 2
    unfold node
    rw [show 1 - (k:ℝ)/(n+k) = n/(n+k : ℝ) by field_simp; ring]
    field_simp
  · have he : 2/3 ≤ node n k := by
      rw [node, le_div_iff₀ hd]
      linarith [show 2*(n:ℝ) < k by exact_mod_cast lt_of_not_ge hk]
    rw [F_hot _ he, max_eq_left]
    rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (lt_of_not_ge hk).le

theorem central_lower {n : ℕ} (hn : 0 < n) : (n:ℝ)*(2*n-1)/2 ≤ central n := by
  have h := Nat.choose_le_centralBinom 2 n
  rw [Nat.choose_two_right, Nat.centralBinom, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  unfold central
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hn' : (n:ℝ)*(↑(2*n-1) : ℝ) ≤ (↑((2*n).choose n) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega)] at hn'
  push_cast at hn'
  exact hn'

theorem central_ge {n : ℕ} (hn : 0 < n) : 2*(n:ℝ)-1 ≤ central n := by
  rcases eq_or_ne n 1 with rfl | hn'
  · norm_num [central, Nat.choose]
  · have h : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    nlinarith [central_lower hn]

theorem v_anti {n : ℕ} (hn : 0 < n) : Antitone (v n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  intro i j h
  apply Nat.cast_le.mpr
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (central_pos _).le
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact sub_le_sub_left (by exact_mod_cast h) _

theorem v_zero {n k : ℕ} (hn : 0 < n) (hk : 2*n < k) : v n k = 0 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : 2*(n:ℝ)+1 ≤ k := by exact_mod_cast hk
  have hf : profile n k ≤ 0 :=
    (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rw [v, Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (central_pos _).le hf), Nat.cast_zero]

theorem v_pos {n k : ℕ} (hn : 0 < n) (hk : k ≤ 2*n) : 0 < v n k := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ 2*n := by exact_mod_cast hk
  rw [v, Nat.cast_pos, Nat.floor_pos, mul_comm, ← div_le_iff₀ (central_pos n)]
  apply le_min
  · rw [div_le_one (central_pos n)]
    linarith [central_ge hn]
  · exact div_le_div₀ (by linarith) (by linarith) (by linarith) (central_ge hn)

theorem base_approx {n : ℕ} (hn : 0 < n) (k : ℕ) :
    |base n k / (central n * multiplicity n k) - F (node n k)| ≤ 2/n := by
  have hc := central_pos n
  have hd := multiplicity_pos hn k
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (n:ℝ) ≤ central n := by linarith [central_ge hn]
  rw [base, mul_comm _ (v n k), mul_div_mul_right _ _ hd.ne', F_node hn]
  by_cases hk : k ≤ 2*n
  · have hk' : (k:ℝ) ≤ 2*n := by exact_mod_cast hk
    have hnn : 0 ≤ 1-(k:ℝ)/(2*n) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact hk'
    rw [max_eq_right hnn]
    have hlo : 1 - (k:ℝ)/(2*n) ≤ profile n k := by
      refine le_min (sub_le_self _ (by positivity)) ?_
      have : 0 < 2*(n:ℝ)-1 := by linarith
      field_simp
      linarith
    have hhi : profile n k ≤ 1 - (k:ℝ)/(2*n) + 2/n := by
      refine (min_le_right _ _).trans ?_
      have : 0 < 2*(n:ℝ)-1 := by linarith
      field_simp
      linarith
    have hf : v n k ≤ central n * profile n k :=
      Nat.floor_le (mul_nonneg hc.le (hnn.trans hlo))
    have hg : central n * profile n k < v n k + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have hv : profile n k - 1/central n ≤ v n k/central n := by
        field_simp
        linarith
      have hx : (1:ℝ)/central n ≤ 2/n := div_le_div₀ (by norm_num) (by norm_num) (by positivity) hh
      linarith
    · have hv : v n k / central n ≤ profile n k :=
        (div_le_iff₀ hc).mpr (by linarith)
      linarith
  · have hk' : 2*(n:ℝ) < k := by exact_mod_cast lt_of_not_ge hk
    have hle : 1-(k:ℝ)/(2*n) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      linarith
    rw [max_eq_left hle, v_zero hn (by omega), zero_div, sub_zero, abs_zero]
    positivity

theorem v_first {n : ℕ} (hn : 0 < n) : v n 0 = central n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : profile n 0 = 1 := by
    rw [profile, min_eq_left]
    rw [le_div_iff₀ (by linarith)]
    simp; linarith
  have hc : central n = ((n.centralBinom / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_div_charZero (Nat.two_dvd_centralBinom_of_one_le hn)]
    simp [central, Nat.centralBinom]
  rw [v, h, mul_one, hc, Nat.floor_natCast]

private theorem profile_eq {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    profile n k = (2*(n:ℝ)+1-k)/(2*n-1) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [profile, min_eq_right]
  rw [div_le_one (by linarith)]
  linarith

private theorem power_lower {l : ℕ} (h : 8 ≤ l) : 16*(l:ℝ) ≤ (2:ℝ)^l := by
  induction l, h using Nat.le_induction with
  | base => norm_num
  | succ l h ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [show (8:ℝ) ≤ l by exact_mod_cast h]

/-- The drop at the preceding column absorbs the perturbation amplitude. -/
theorem absorption {m : ℕ} (hm : 32 ≤ m) :
    amplitude m ≤ multiplicity (4*m) m * (v (4*m) (m-1) - v (4*m) m) := by
  have hp : 0 < 4*m := by omega
  have hm' : (32:ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 < 2*((4*m:ℕ):ℝ)-1 := by push_cast; linarith
  have hc := central_pos (4*m)
  have hratio : 2 ≤ central (4*m) / (2*((4*m:ℕ):ℝ)-1) := by
    rw [le_div_iff₀ hD]
    have h := central_lower hp
    push_cast at h ⊢
    nlinarith
  have hdrop : central (4*m) / (2*((4*m:ℕ):ℝ)-1) / 2 ≤
      v (4*m) (m-1) - v (4*m) m := by
    have hlo : central (4*m) * profile (4*m) (m-1) < v (4*m) (m-1) + 1 :=
      Nat.lt_floor_add_one _
    have hhi : v (4*m) m ≤ central (4*m) * profile (4*m) m := by
      apply Nat.floor_le
      rw [profile_eq hp (by omega)]
      refine mul_nonneg hc.le (div_nonneg ?_ hD.le)
      push_cast; linarith
    have hsub : central (4*m) * profile (4*m) (m-1) - central (4*m)*profile (4*m) m =
        central (4*m) / (2*((4*m:ℕ):ℝ)-1) := by
      rw [profile_eq hp (by omega), profile_eq hp (by omega), Nat.cast_sub (by omega),
        Nat.cast_one]
      ring
    linarith
  have hfrac : ((1/2:ℝ)^(m/4) / 10) ≤ (1 / (2*((4*m:ℕ):ℝ)-1)) / 2 := by
    have hbound : (m:ℝ) ≤ 4*((m/4:ℕ):ℝ)+3 := by exact_mod_cast (show m ≤ 4*(m/4)+3 by omega)
    have hl := power_lower (show 8 ≤ m/4 by omega)
    rw [div_pow, one_pow]
    field_simp
    push_cast
    linarith
  refine (amplitude_small (show 0 < m by omega)).trans ?_
  rw [mul_comm (central _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (multiplicity_pos hp _).le
  refine (mul_le_mul_of_nonneg_left hfrac hc.le).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
  exact hdrop

theorem perturb_zero {m k : ℕ} (h : 5*m < k) : perturb m k = 0 := by
  simp [perturb, Nat.choose_eq_zero_of_lt (show 4*m < k-m by omega)]

theorem shifted_positive {m k : ℕ} (hm : 32 ≤ m) (hk : k ≤ 2*(4*m)) :
    0 < base (4*m) k + perturb m k := by
  have hp : 0 < 4*m := by omega
  have hd := multiplicity_pos hp k
  have hc := central_pos (4*m)
  by_cases h : 5*m < k
  · rw [perturb_zero h, add_zero, base]
    exact mul_pos hd (v_pos hp hk)
  have hnode : (1:ℝ)/3 ≤ F (node (4*m) k) := by
    rw [F_node hp]
    refine le_trans ?_ (le_max_right _ _)
    have h' : (k:ℝ) ≤ 5*m := by exact_mod_cast le_of_not_gt h
    push_cast
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  have he := (abs_le.mp (base_approx hp k)).1
  have he' : (2:ℝ)/(↑(4*m:ℕ)) ≤ 1/10 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [show (32:ℝ) ≤ m by exact_mod_cast hm]
  have hb : (1:ℝ)/10 < base (4*m) k / (central (4*m) * multiplicity (4*m) k) := by linarith
  rw [lt_div_iff₀ (by positivity)] at hb
  linarith [(abs_le.mp (perturb_bound (show 0 < m by omega) k)).1]

theorem peak_error {m : ℕ} (hm : 0 < m) (he : Even m) :
    |perturb m (2*m) / (central (4*m) * multiplicity (4*m) (2*m)) - 1/10| ≤
      1/(4*(m:ℝ)) := by
  have hc := central_pos (4*m)
  have h := peak_pos hm
  have hδ := peak_le_one hm
  have hb : 4*(m:ℝ) ≤ central (4*m) := by
    have ht := central_ge (show 0 < 4*m by omega)
    push_cast at ht
    linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  have hl : central (4*m) / (10*ratio m m) < amplitude m + 1 :=
    Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at hl
  have hy : |amplitude m * ratio m m / central (4*m) - 1/10| ≤ 1 / central (4*m) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith [amplitude_le hm]
  rw [perturb, ite_eq_left (by omega), show 2*m-m = m by omega, he.neg_one_pow, mul_one,
    show 2*m = m+m by omega]
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) hb)
  convert hy using 1
  unfold ratio
  apply congrArg (abs : ℝ → ℝ)
  ring

end Magnetization.Separation
