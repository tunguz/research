import Mathlib.Analysis.SpecialFunctions.Exp
import EvansProduct
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- The two matrices lie in independent entrywise boxes. We certify opposite
orientations using common row and column transformations. No assumption about
the signs or even the invertibility of the transformations is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Matrix Set Finset
noncomputable section
namespace PC3461.Evans

abbrev Mat := Matrix Ix Ix ℝ

def realMat (a : MatZ) : Mat := Matrix.of fun i j => (a i j : ℝ)

def InBox (a : MatZ) (H : Mat) : Prop :=
  ∀ i j, |10^40 * H i j - (a i j : ℝ)| ≤ 2

def transform (H : Mat) : Mat :=
  realMat pre * ((10^40 : ℝ) • H) * realMat post

theorem realMat_mul (a b : MatZ) : realMat (a * b) = realMat a * realMat b := by
  ext i j
  simp [realMat, Matrix.mul_apply]

private theorem product_bound {A B : Mat} {a b : ℝ}
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : Ix) :
    |(A * B) i j| ≤ 15 * (a*b) := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ha : 0 ≤ a := (abs_nonneg _).trans (hA i j)
  have h : ∀ k ∈ (univ : Finset Ix), |A i k * B k j| ≤ a*b := by
    intro k _
    rw [abs_mul]
    exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ha
  simpa [Ix] using sum_le_card_nsmul _ _ _ h

theorem error_bound {a left : MatZ} {H : Mat} (h : InBox a H)
    (hl : ∀ i j, times pre a i j - left i j = 0) (i j : Ix) :
    |transform H i j - (times left post i j : ℝ)| ≤ 10^80 := by
  have hl' : left = pre * a := by
    rw [← times_eq]
    exact Matrix.ext fun k l => (sub_eq_zero.mp (hl k l)).symm
  have hp : ∀ k l, |realMat pre k l| ≤ 10^43 := by
    intro k l
    change |(pre k l : ℝ)| ≤ 10^43
    exact_mod_cast pre_bound k l
  have hq : ∀ k l, |realMat post k l| ≤ 10^28 := by
    intro k l
    change |(post k l : ℝ)| ≤ 10^28
    exact_mod_cast post_bound k l
  have hb : ∀ k l, |((10^40 : ℝ) • H - realMat a) k l| ≤ 2 := by
    intro k l
    exact h k l
  have he := product_bound (product_bound hp hb) hq i j
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply] at he
  change |transform H i j - realMat (times left post) i j| ≤ 10^80
  rw [times_eq, realMat_mul, hl', realMat_mul]
  exact he.trans (by norm_num)

private theorem pos_det {A : Mat} (hd : ∀ i, 10^87 < A i i)
    (ho : ∀ i j, i ≠ j → |A i j| ≤ 2*10^85) : 0 < A.det := by
  let f (t : ℝ) : Mat := (1-t) • (1 : Mat) + t • A
  have cf : Continuous (fun t => (f t).det) :=
    Continuous.matrix_det (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hz : ∀ t ∈ Icc (0:ℝ) 1, (f t).det ≠ 0 := by
    intro t ht
    refine det_ne_zero_of_sum_row_lt_diag ?_
    intro k
    have hsum : ∀ j ∈ (univ.erase k), ‖f t k j‖ ≤ t * (2*10^85) := by
      intro j hj
      have hkj := (mem_erase.mp hj).1.symm
      simpa [f, Matrix.one_apply, hkj, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
        using mul_le_mul_of_nonneg_left (ho k j hkj) ht.1
    refine (sum_le_card_nsmul _ _ _ hsum).trans_lt ?_
    rw [card_erase_of_mem (mem_univ k), card_univ, nsmul_eq_mul]
    have hcard : Fintype.card Ix = 15 := Fintype.card_fin _
    rw [hcard, Real.norm_eq_abs]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    simp only [f, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one]
    norm_num
    linarith [ht.1, ht.2, mul_le_mul_of_nonneg_left (hd k).le ht.1]
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = A := by simp [f]
  have hn := hz 1 (right_mem_Icc.mpr zero_le_one)
  rw [h1] at hn
  by_contra! h
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' zero_le_one cf.continuousOn
    (show (0:ℝ) ∈ Ioo (f 1).det (f 0).det by rw [h1,h0,det_one]; exact ⟨lt_of_le_of_ne h hn,zero_lt_one⟩)
  exact hz t (Ioo_subset_Icc_self ht) he


private theorem off_bound {a l : MatZ} {H : Mat} (h : InBox a H)
    (hl : ∀ i j, times pre a i j - l i j = 0)
    (ho : ∀ i j, i ≠ j → |times l post i j| ≤ 10^85)
    (i j : Ix) (hne : i ≠ j) : |transform H i j| ≤ 2*10^85 := by
  have he := abs_le.mp (error_bound h hl i j)
  have h₁ : |(times l post i j : ℝ)| ≤ 10^85 := by exact_mod_cast ho i j hne
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith

theorem lower_sign {H : Mat} (h : InBox boxLo H) : 0 < (transform H).det := by
  refine pos_det (fun i => ?_) (off_bound h lo_times lo_off)
  have he := abs_le.mp (error_bound h lo_times i i)
  have h₁ : (5:ℝ)*10^87 < (times leftLo post i i : ℝ) := by exact_mod_cast lo_diag i
  linarith

theorem upper_sign {H : Mat} (h : InBox boxHi H) : (transform H).det < 0 := by
  let d (i : Ix) : ℝ := if i = 11 then -1 else 1
  have hd : (diagonal d).det = -1 := by
    rw [det_diagonal]
    simp [d]
  have hd₁ (i : Ix) : |d i| = 1 := by unfold d; split <;> norm_num
  have hpos : 0 < (diagonal d * transform H).det := by
    apply pos_det
    · intro i
      rw [diagonal_mul]
      have he := error_bound h hi_times i i
      have he' : |d i * (transform H i i - (times leftHi post i i : ℝ))| ≤ 10^80 := by
        rw [abs_mul, hd₁, one_mul]
        exact he
      rw [mul_sub, abs_le] at he'
      have hf : d i = (flip i : ℝ) := by simp [d,flip]
      have h₁ : (5:ℝ)*10^87 < d i * (times leftHi post i i : ℝ) := by
        rw [hf]
        exact_mod_cast hi_diag i
      linarith
    · intro i j hij
      rw [diagonal_mul, abs_mul, hd₁, one_mul]
      exact off_bound h hi_times hi_off i j hij
  rwa [det_mul, hd, neg_one_mul, neg_pos] at hpos

def lo : ℝ := 282020163615369383 / 10^20
def hi : ℝ := 282020163615369385 / 10^20

theorem bracket : 0 < lo ∧ lo < hi := by norm_num [lo,hi]

/-- The raw endpoint matrices have opposite orientations, for arbitrary
independent perturbations throughout the two integer boxes. -/
theorem opposite {A B : Mat} (ha : InBox boxLo A) (hb : InBox boxHi B) :
    A.det * B.det < 0 := by
  have hp := lower_sign ha
  have hn := upper_sign hb
  let c := (realMat pre).det * ((10^40:ℝ) ^ Fintype.card Ix) * (realMat post).det
  have he (M : Mat) : (transform M).det = c * M.det := by
    rw [transform, det_mul, det_mul, det_smul]
    unfold c
    ring
  rw [he] at hp hn
  have hm := mul_neg_of_pos_of_neg hp hn
  rw [mul_mul_mul_comm] at hm
  exact neg_of_mul_neg_right hm (mul_self_nonneg c)

/-- The sign theorem and the intermediate value theorem produce a genuine
kernel vector for every continuous family satisfying these entrywise bounds. -/
theorem crossing {H : ℝ → Mat} (hc : ContinuousOn H (Icc lo hi))
    (hl : InBox boxLo (H lo)) (hu : InBox boxHi (H hi)) :
    ∃ σ ∈ Ioo lo hi, ∃ v : Ix → ℝ, v ≠ 0 ∧ H σ *ᵥ v = 0 := by
  have hdet : ContinuousOn (fun s => (H s).det) (Icc lo hi) := by
    have hd : Continuous (fun A : Mat => A.det) := Continuous.matrix_det (A := fun x : Mat => x) continuous_id
    exact hd.comp_continuousOn hc
  have hs := opposite hl hu
  have hz : (0 : ℝ) ∈ (fun s => (H s).det) '' Ioo lo hi := by
    rcases (mul_neg_iff.mp hs) with h | h
    · exact intermediate_value_Ioo' bracket.2.le hdet ⟨h.2,h.1⟩
    · exact intermediate_value_Ioo bracket.2.le hdet ⟨h.1,h.2⟩
  obtain ⟨s,hs',e⟩ := hz
  exact ⟨s, hs', Matrix.exists_mulVec_eq_zero_iff.mpr e⟩

#print axioms error_bound
#print axioms lower_sign
#print axioms upper_sign
#print axioms opposite
#print axioms crossing
end PC3461.Evans
