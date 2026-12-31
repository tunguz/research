import Magnetization.CertificateGasModel
import Magnetization.CertificateQpoly
import Magnetization.CertificateLogConverse
import Magnetization.HalfPlane

/-!
# The real diameter for a finite graph of maximum degree six

An edge across the cut contributes √y. Each absent neighbour contributes
the same factor as an edge to an exterior plus spin. This realizes the
LLQS polynomial as a ferromagnetic configuration sum with site-dependent
activities. Continuity of each logarithmic derivative coefficient brings
the bound to y = 0, even for a six-regular component.
-/

noncomputable section
namespace Magnetization.Certificate.Outer

open Finset Polynomial Real Filter Topology
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma boundary_twice (hdeg : ∀ i, (nbr G univ i).card ≤ 6) (S : Finset V) :
    (∑ i ∈ S, (nbr G (univ \ S) i).card) + (∑ i ∈ S, (6 - (nbr G univ i).card)) =
      2 * (3 * S.card - IsingGalois.edgesIn G S) := by
  have h : (∑ i ∈ S, (nbr G (univ \ S) i).card) +
      (∑ i ∈ S, (6 - (nbr G univ i).card)) + 2 * edgeCount G S = S.card * 6 := by
    rw [edgeCount_twice, ← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ S, 6 := by
        refine sum_congr rfl fun i _ ↦ ?_
        have hn : nbr G (univ \ S) i = nbr G univ i \ nbr G S i := by
          ext j
          simp [nbr]
          tauto
        have hsub : nbr G S i ⊆ nbr G univ i := filter_subset_filter _ (subset_univ S)
        rw [hn]
        have := card_sdiff_add_card_eq_card hsub
        have := hdeg i
        omega
      _ = _ := by simp
  rw [← edgeCount_eq_edgesIn]
  omega

private def cutInteraction (y : ℝ) (i j : V) : ℝ := if G.Adj i j then √y else 1

private def siteActivity (y : ℝ) (z : ℂ) (i : V) : ℂ :=
  z * (√y : ℂ) ^ (6 - (nbr G univ i).card)

private lemma cut_value (y : ℝ) (S : Finset V) :
    cutWeight (cutInteraction G y) univ S =
      √y ^ (∑ i ∈ S, (nbr G (univ \ S) i).card) := by
  rw [cutWeight, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  unfold cutInteraction nbr
  rw [← prod_const, prod_filter]

private lemma eval_config (hdeg : ∀ i, (nbr G univ i).card ≤ 6)
    {y : ℝ} (hy : 0 ≤ y) (z : ℂ) :
    (specialized G (y : ℂ)).eval z =
      configSum (cutInteraction G y) univ (siteActivity G y z) (fun _ ↦ 1) := by
  rw [specialized, IsingGalois.Qpoly, Polynomial.map_sum, eval_finsetSum, configSum, powerset_univ]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eval_mul, eval_C, eval_pow, eval_X,
    coe_eval₂RingHom, eval₂_pow, eval₂_X, cut_value, Complex.ofReal_pow, mul_one]
  have hs : (√y : ℂ)^2 = (y : ℂ) := by rw [← Complex.ofReal_pow, sq_sqrt hy]
  unfold siteActivity
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, mul_left_comm,
    ← pow_add, boundary_twice G hdeg S, pow_mul, hs, mul_comm]

private lemma positive_real_zero_free (hdeg : ∀ i, (nbr G univ i).card ≤ 6)
    {y : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (specialized G (y : ℂ)).eval z ≠ 0 := by
  by_cases h₀ : z = 0
  · rw [h₀, ← coeff_zero_eq_eval_zero, specialized_coeff_zero]
    exact one_ne_zero
  have hr := sqrt_pos.mpr hy.1
  have hr' : √y ≤ 1 := by simpa using sqrt_le_sqrt hy.2
  rw [eval_config G hdeg hy.1.le]
  apply configSum_ne_zero
  · intro i j
    unfold cutInteraction
    split
    · exact ⟨hr, hr'⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  · intro i j
    unfold cutInteraction
    by_cases h : G.Adj i j
    · simp [h, h.symm]
    · have h' : ¬ G.Adj j i := fun h' ↦ h h'.symm
      simp [h, h']
  · intro i _
    rw [siteActivity, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨mul_pos (norm_pos_iff.mpr h₀) (pow_pos hr _),
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr')).trans_lt hz⟩

private lemma logDeriv_positive_real (hdeg : ∀ i, (nbr G univ i).card ≤ 6)
    {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    ‖IsingGalois.logDerivCoeff (specialized G (y : ℂ)) j‖ ≤ (Fintype.card V : ℝ) := by
  have hb := logDerivCoeff_bound _ (specialized_coeff_zero G (y : ℂ)) 0
    (fun z hz ↦ positive_real_zero_free G hdeg hy (z := z) (by simpa using hz)) hj
  rw [mul_zero, exp_zero, mul_one] at hb
  exact hb.trans (Nat.cast_le.mpr (specialized_natDegree_le _ _))

/-- Unit bound after division by the number of sites. -/
theorem logDeriv_real (hdeg : ∀ i, (nbr G univ i).card ≤ 6)
    {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖IsingGalois.logDerivCoeff (specialized G (y : ℂ)) j‖ ≤ (Fintype.card V : ℝ) := by
  rcases hy.1.eq_or_lt with he | hp
  · subst y
    have hc : Continuous (fun x : ℝ ↦
        ‖IsingGalois.logDerivCoeff (specialized G (x : ℂ)) j‖) := by
      simp only [specialized_logDerivCoeff, coe_eval₂RingHom, eval₂_eq_eval_map]
      exact (Polynomial.continuous _ |>.comp Complex.continuous_ofReal).norm
    refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    exact logDeriv_positive_real G hdeg hj hx
  · exact logDeriv_positive_real G hdeg hj ⟨hp, hy.2⟩

/-- At y = 0 as well, the coefficient estimate excludes all zeros in the
open activity disk. -/
theorem real_zero_free (hdeg : ∀ i, (nbr G univ i).card ≤ 6)
    {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (specialized G (y : ℂ)).eval z ≠ 0 := by
  refine zero_free_of_logDerivCoeff_bound _ (specialized_coeff_zero G (y:ℂ))
    0 (Fintype.card V) (fun j hj ↦ ?_) z (by simpa using hz)
  rw [mul_zero, exp_zero, mul_one]
  exact logDeriv_real G hdeg hj hy

end Magnetization.Certificate.Outer
