import Magnetization.RCCovariance
import Magnetization.RCEntrance
import Magnetization.LongSum

/-!
# Susceptibility and long connections

The upper bound uses only that the probability of missing a set is at
most one, together with the single-unit inequality for the marked current.
-/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

variable {V : Type} [DecidableEq V]

theorem cov_pieces (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i j : V)
    (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j = ∑ T ∈ A.powerset, piece E K h A T i j := by
  rw [covariance E hE hK hh A i j hi hj]
  exact sum_congr rfl fun T ht => (piece_eq E hE hK hh A T i j (mem_powerset.mp ht)).symm

theorem w_nonneg (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A T : Finset V) (i j : V) (ht : T ⊆ A) :
    0 ≤ w E K h A T i j := by
  rw [w_eq_event_all E hE hK hh A T i j ht]
  exact div_nonneg (tsum_nonneg (Set.indicator_nonneg
    (fun n _ => currentWeight_nonneg _ _ (fun e _ => J_nn hK hh e) n))) (Z_pos E hK hh _).le

private theorem mixed_bounds (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, 0 ≤ J e) (hF : ∀ e ∈ F, 0 ≤ J e) (P : SimpleGraph V → Prop) :
    0 ≤ mixed E F J P ∧ mixed E F J P ≤ currentSum E J ∅ * currentSum F J ∅ := by
  have hw := (summable_currentWeight E J hE).mul_of_nonneg (summable_currentWeight F J hF)
    (currentWeight_nonneg E J hE) (currentWeight_nonneg F J hF)
  have hn : ∀ p : (E → ℕ) × (F → ℕ), 0 ≤ currentWeight E J p.1 * currentWeight F J p.2 :=
    fun p => mul_nonneg (currentWeight_nonneg E J hE _) (currentWeight_nonneg F J hF _)
  rw [← mixed_total E F J hE hF]
  exact ⟨tsum_nonneg (Set.indicator_nonneg (fun p _ => hn p)),
    (hw.indicator _).tsum_le_tsum (Set.indicator_le_indicator_of_subset
      (fun p hp => ⟨hp.1, hp.2.1, trivial⟩) hn) (hw.indicator _)⟩

theorem D_mem (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (A T : Finset V) : D E K h A T ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := mul_pos (Z_pos E hK hh (full A)) (Z_pos E hK hh (full (A \ T)))
  have hm := mixed_bounds (bonds E (full A)) (bonds E (full (A \ T))) (J K h)
    (fun e _ => J_nn hK hh e) (fun e _ => J_nn hK hh e)
    (fun G => ∀ x ∈ sites T, ¬ G.Reachable none x)
  exact ⟨div_nonneg hm.1 hp.le, (div_le_one hp).mpr hm.2⟩

theorem mean_le_one (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i : V) :
    mean E K h A i ≤ 1 := by
  apply (div_le_one (part_pos E K h A)).mpr
  exact sum_le_sum fun s _ => mul_le_of_le_one_left (Real.exp_pos _).le
    (by unfold spin; split <;> norm_num)

/-- Equation (chi) for arbitrary finite graphs, with the diagonal included. -/
theorem chi (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (A : Finset V) (i : V) (hi : i ∈ A) :
    (∀ j ∈ A, 0 ≤ cov E K h A i j) ∧
      h * (∑ j ∈ A, cov E K h A i j) ≤ mean E K h A i ∧ mean E K h A i ≤ 1 := by
  refine ⟨?_, ?_, mean_le_one E K h A i⟩
  · intro j hj
    rw [covariance E hE hK hh A i j hi hj]
    exact sum_nonneg fun T ht => mul_nonneg
      (w_nonneg E hE hK hh A T i j (mem_powerset.mp ht)) (D_mem E hK hh A T).1
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hh) (mass_bound E hE hK hh A i hi)
    rw [sum_congr rfl (fun j hj => covariance E hE hK hh A i j hi hj), sum_comm]
    refine sum_le_sum fun T ht => ?_
    have hsub := mem_powerset.mp ht
    refine le_trans (sum_le_sum fun j _ => mul_le_of_le_one_right
      (w_nonneg E hE hK hh A T i j hsub) (D_mem E hK hh A T).2) (le_of_eq ?_)
    exact (sum_subset hsub (fun j _ hj => by simp [w, hj])).symm

variable [Fintype V]

theorem long_cov (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (O : Finset V) (i : V) (_hi : i ∉ O) :
    (∑ j ∈ O, cov E K h univ i j) =
      ∑ p ∈ longPairs E K h O i, mass E K h univ p.2 i p.1 * miss E K h univ p.2 := by
  rw [longPairs, sum_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [RC.cov_eq_miss E hE hK hh univ i j (mem_univ _) (mem_univ _)]
  refine sum_congr rfl fun T _ => ?_
  by_cases hm : mass E K h univ T i j = 0 <;> simp [hm]

theorem long_mass (E : Finset (V × V)) (hE : Oriented E)
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (O : Finset V) (i : V) :
    h * (∑ p ∈ longPairs E K h O i, mass E K h univ p.2 i p.1) ≤ mean E K h univ i := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hh) (RC.mass_sum E hE hK hh univ i (mem_univ _))
  rw [longPairs, sum_filter, sum_product, sum_comm]
  refine sum_le_sum fun T _ => ?_
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun _ hj => (mem_filter.mp hj).2.1) ?_
  intro j hj _
  rw [← w_eq_mass E hE hK hh univ T i j (subset_univ _) hj]
  exact w_nonneg E hE hK hh _ _ i j (subset_univ _)

end Magnetization.RC
