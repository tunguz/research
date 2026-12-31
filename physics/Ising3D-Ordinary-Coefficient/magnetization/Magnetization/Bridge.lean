import Magnetization.Model
import Magnetization.Stirling
import Magnetization.Pairs
import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.PaperII.Results.Arithmetic.DivisibilityAndDegree
import Ising.Shared.Criticality.WalkBounds.Main
import Ising.PaperII.Pressure.Truncation.Append

/-!
# Matching the model and the two averages

The proofs below use the proofs of C8 and C18, including their identification
with the torus definitions. The temperature endpoints are handled separately.
-/
open IsingGalois Polynomial Filter Topology
noncomputable section
namespace Magnetization

theorem ordinary_integral {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ z : ℤ, ordinary n k = z := by
  obtain ⟨P,_,hP,_⟩ := divisibility_and_degree n hn
  exact ⟨P.coeff k, by simp [ordinary,hP,coeff_map]⟩

theorem entry_zero_of_degree {n k : ℕ} (hn : 0 < n) (hk : 2*n < k) :
    entry n k = 0 := by
  obtain ⟨P,_,hP,hdeg⟩ := divisibility_and_degree n hn
  have h : (Bpoly n).natDegree < k := by
    rw [hP]
    exact natDegree_map_le.trans_lt (hdeg.trans_lt hk)
  simp [entry, ordinary, coeff_eq_zero_of_natDegree_lt h]

theorem row_zero {n : ℕ} (hn : 0 < n) : (row n).eval 0 = 1 := by
  rw [eval_row, ch_Bval_eq n hn, (Ising3D.p2F_B_eval_zero n hn).2, sub_zero, one_pow, one_mul]
  apply (div_eq_one_iff_eq (central_pos n).ne').mpr
  rw [central, Nat.centralBinom]
  ring

theorem entry_zero_column {n : ℕ} (hn : 0 < n) : entry n 0 = 1 := by
  rw [← extract_row hn, extract_zero, row_zero hn]

/-- The available non-backtracking walk bound is stronger than the
high-temperature cutoff the ordinary-coefficient theorem needs. -/
theorem hot {y : ℝ} (h : 2/3 ≤ y) (hy : y ≤ 1) : M y = 0 := by
  have hy0 : 0 < y := by linarith
  rw [M, ite_eq_right hy0.ne', chA_aux_spontaneousMag y hy0 hy]
  apply Ising3D.quickEvalHt_spontaneousMagnetization_eq_zero
    (Ising3D.p2F_K_nonneg y ⟨hy0,hy⟩)
  have he : Real.exp (-2 * Ising3D.p2F_K y) ^ 2 = y := by
    rw [sq, ← Real.exp_add, show -2 * Ising3D.p2F_K y + -2 * Ising3D.p2F_K y =
      -4 * Ising3D.p2F_K y by ring]
    exact Ising3D.p2F_y_K y hy0
  nlinarith [Real.exp_pos (-2 * Ising3D.p2F_K y)]

theorem exact_hot {n : ℕ} (hn : 0 < n) {y : ℝ} (h : 3/4 < y) (hy : y < 1) :
    entry n (column n y) = M y := by
  rw [entry_zero_of_degree hn (column_high hn h hy), hot (by linarith) hy.le]

theorem pair_average {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Pairs.wang n j (ordinary n) = Pairs.conditionalAverage n j (entry n) :=
  Pairs.wang_eq_conditionalAverage n j hn (ordinary n)

theorem row_average {n : ℕ} (hn : 0 < n) (y : ℝ) :
    (row n).eval y = ∑ k ∈ Finset.range (2*n+1),
      (1-y)^n * y^k * multiplicity n k * entry n k := by
  obtain ⟨P,_,hP,hdeg⟩ := divisibility_and_degree n hn
  have hd : (Bpoly n).natDegree < 2*n+1 := by
    rw [hP]
    exact natDegree_map_le.trans_lt (Nat.lt_succ_of_le hdeg)
  rw [eval_row, Bval, aeval_eq_sum_range' hd, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm := multiplicity_pos hn k
  have hc := central_pos n
  rw [Algebra.smul_def,eq_ratCast,entry,ordinary]
  field_simp

/-- The averaged row converges unconditionally, including both endpoints. -/
theorem row_limit {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n : ℕ => (row n).eval y) atTop (𝓝 (M y)) := by
  rcases hy.1.eq_or_lt with h0 | h0
  · subst y
    simp only [M,ite_true]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0:ℕ)).mono
      (fun _ hn => (row_zero hn).symm))
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have ht := (zero_field_remainder y h0 hy.2).2.1.div tendsto_scaled_central
    (by positivity)
  rw [div_div_div_cancel_right₀ hp.ne', div_one] at ht
  rw [M, ite_eq_right h0.ne']
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hbin : 0 < ((2*n).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hs : 0 < Real.sqrt n := by positivity
  change Real.sqrt n * moment n y / (Real.sqrt n * (((2*n).choose n : ℝ) / 4^n)) = _
  rw [eval_row, moment, central, div_pow]
  field_simp


theorem le_response {y h : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) (hh : 0 < h) :
    magnetization y h - spontaneousMag y ≤ response h := by
  apply le_csSup _ (Set.mem_image_of_mem _ hy)
  refine ⟨1, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change magnetization z h - spontaneousMag z ≤ 1
  rw [chP_aux_magnetization_eq z hz.1 hz.2, chA_aux_spontaneousMag z hz.1 hz.2]
  exact (sub_le_self _ (Ising3D.spontaneousMagnetization_nonneg _)).trans
    (Ising3D.exAG_mag_bounds _ (Ising3D.p2F_K_nonneg z hz) h hh).2

theorem response_lower {h : ℝ} (hh : 0 < h) : Real.tanh h ≤ response h := by
  have hz : spontaneousMag 1 = 0 := by
    simpa [M] using hot (y := 1) (by norm_num) le_rfl
  have h1 := le_response (y := 1) ⟨zero_lt_one, le_rfl⟩ hh
  rw [magnetization, (magnetization_formula 1 zero_lt_one le_rfl h hh.ne').2.deriv, hz] at h1
  simpa [calBval,xiOf] using h1

end Magnetization
