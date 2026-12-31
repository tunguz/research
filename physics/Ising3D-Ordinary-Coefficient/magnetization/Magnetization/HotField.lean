import Ising.PaperII.Results.Pressure.IntervalUniqueness
import Ising.PaperII.MagneticField.Response.SusceptibilityBound
import Ising.Shared.Criticality.WalkBounds.Trail
import Ising.Shared.Lattice.Graphs.FieldMonotone
import Ising.Shared.Foundations.BoxSplit
import Magnetization.RowKernel
import Magnetization.Rate

/-!
# The small-coupling case of Appendix A

The LLQS path inequality controls each correlation once we pin its
terminal spin. Summing over endpoints gives a geometric bound for the
susceptibility and hence the explicit high-temperature estimate of §3.
-/

namespace Magnetization

open IsingGalois Ising3D

theorem field_le_fieldRate {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    h ≤ fieldRate h := by
  have hp : h ≤ h ^ ((1 : ℝ) / 5) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
      (show (1 : ℝ) / 5 ≤ 1 by norm_num)
  have hl : 1 ≤ Real.log (Real.exp 1 / h) := by
    rw [Real.log_div (Real.exp_pos _).ne' hh.1.ne', Real.log_exp]
    exact (le_sub_self_iff _).2 (Real.log_nonpos hh.1.le hh.2)
  exact hp.trans (le_mul_of_one_le_right (hh.1.le.trans hp)
    (Real.one_le_rpow hl (by norm_num)))

private theorem sum_pin {Λ : Finset Site} {y : Site} (hy : y ∈ Λ)
    (f : Finset Site → ℝ) (hflip : ∀ S, f (Λ \ S) = f S) :
    ∑ S ∈ Λ.powerset, f S = 2 * ∑ S ∈ (Λ.erase y).powerset, f S := by
  have h : ∑ S ∈ (Λ.erase y).powerset, f S =
      ∑ S ∈ (Λ.erase y).powerset, f (insert y S) := by
    refine Finset.sum_nbij' (fun S ↦ Λ.erase y \ S) (fun S ↦ Λ.erase y \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _
      simp
    · intro S _
      simp
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · intro S hS
      have hnot : y ∉ S := fun hs ↦ Finset.notMem_erase y Λ (Finset.mem_powerset.mp hS hs)
      have heq : insert y (Λ.erase y \ S) = Λ \ S := by
        ext x
        by_cases hx : x = y
        · subst x
          simp [hy, hnot]
        · simp [hx]
      rw [heq, hflip]
  have hp := Finset.sum_powerset_insert (Finset.notMem_erase y Λ) f
  rw [Finset.insert_erase hy, ← h, ← two_mul] at hp
  exact hp

/-- Pinning the spin at `y` to `+1` preserves the free zero-field pair
correlation and changes its observable to just the spin at `x`. -/
theorem gibbs_pin {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) (K : Fin 3 → ℝ) :
    gibbs Λ K 0 (fun S ↦ spin S x * spin S y) =
      quickEvalHt_gibbs (Λ.erase y) (bonds Λ) K (fun S ↦ spin S x) := by
  have hflip (S : Finset Site) : boltzmann Λ K 0 (Λ \ S) = boltzmann Λ K 0 S := by
    rw [boltzmann_flip, boltzmann, zero_mul, add_zero, sub_zero]
  have hweight (S : Finset Site) :
      boltzmann Λ K 0 S = Real.exp (quickEvalHt_energy (bonds Λ) K S) := by
    simp only [boltzmann, zero_mul, add_zero, quickEvalHt_energy, mul_assoc]
  have hnum := sum_pin hy (fun S ↦ spin S x * spin S y * boltzmann Λ K 0 S) (by
    intro S
    rw [spin_flip_of_mem Λ S hx, spin_flip_of_mem Λ S hy, neg_mul_neg, hflip])
  rw [gibbs, partitionFn, hnum, sum_pin hy _ hflip,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), quickEvalHt_gibbs]
  congr 1
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hnot : y ∉ S := fun hs ↦ Finset.notMem_erase y Λ (Finset.mem_powerset.mp hS hs)
    rw [show spin S y = 1 by simp [spin, hnot], mul_one, hweight]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hweight, one_mul]

open Finset

/-! Each trail has at most six choices on the first step. Removing the previous
bond leaves at most five choices for each later step. -/

private def directions (E : Finset (Site × Fin 3)) (x : Site) : Finset (Fin 3 × Bool) :=
  univ.filter fun e ↦ quickEvalHt_bond x e ∈ E

private theorem directions_card (E : Finset (Site × Fin 3)) (x : Site) :
    (directions E x).card ≤ 6 := by
  simpa using Finset.card_le_univ (directions E x)

private theorem after_step_card (E : Finset (Site × Fin 3)) (x : Site) (e : Fin 3 × Bool) :
    (directions (E.erase (quickEvalHt_bond x e)) (quickEvalHt_step x e)).card ≤ 5 := by
  have hs : directions (E.erase (quickEvalHt_bond x e)) (quickEvalHt_step x e) ⊆
      univ.erase (quickEvalHt_rev e) := by
    refine fun d hd ↦ mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    simp [directions, quickEvalHt_bond_step_rev] at hd
  simpa using Finset.card_le_card hs

private theorem step_mem {Λ : Finset Site} {x : Site} {e : Fin 3 × Bool}
    (he : quickEvalHt_bond x e ∈ bonds Λ) : quickEvalHt_step x e ∈ Λ := by
  obtain ⟨hf, hs⟩ := mem_bonds_iff.mp he
  rcases e with ⟨i, _ | _⟩
  · simpa [quickEvalHt_bond, quickEvalHt_step, quickEvalHt_vec, sub_eq_add_neg] using hf
  · simpa [quickEvalHt_bond, quickEvalHt_step, quickEvalHt_vec] using hs

private theorem terminal_sum {Λ : Finset Site} {K : ℝ} (hK : 0 ≤ K) {q : ℝ} (hq : 0 ≤ q)
    (ht : Real.tanh K * (1 + 5 * q) ≤ q) (E : Finset (Site × Fin 3)) (hE : E ⊆ bonds Λ)
    (x : Site) (hx : x ∈ Λ) :
    ∑ y ∈ Λ, quickEvalHt_trail (Λ.erase y) (fun _ ↦ K) E x ≤
      1 + (directions E x).card * q := by
  induction hn : E.card using Nat.strong_induction_on generalizing E x with
  | _ n ih =>
    have hsplit (y : Site) (hy : y ∈ Λ.erase x) :
        quickEvalHt_trail (Λ.erase y) (fun _ ↦ K) E x =
        ∑ e ∈ directions E x, Real.tanh K * quickEvalHt_trail (Λ.erase y) (fun _ ↦ K)
          (E.erase (quickEvalHt_bond x e)) (quickEvalHt_step x e) := by
      have hxy := mem_erase.mpr ⟨(mem_erase.mp hy).1.symm, hx⟩
      rw [quickEvalHt_trail_eq, ite_eq_left hxy, directions, Finset.sum_filter]
      rfl
    rw [← Finset.add_sum_erase _ _ hx, quickEvalHt_trail_eq, ite_eq_right (notMem_erase _ _),
      Finset.sum_congr rfl hsplit, Finset.sum_comm]
    gcongr
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hb := (mem_filter.mp he).2
    have hlt : (E.erase (quickEvalHt_bond x e)).card < n := hn ▸ card_erase_lt_of_mem hb
    have hi := ih _ hlt _ ((erase_subset _ _).trans hE) _ (step_mem (hE hb)) rfl
    have hd : ((directions (E.erase (quickEvalHt_bond x e)) (quickEvalHt_step x e)).card :
        ℝ) ≤ 5 := by exact_mod_cast after_step_card E x e
    rw [← Finset.mul_sum]
    refine le_trans ?_ ht
    apply mul_le_mul_of_nonneg_left _ (quickEvalHt_t_nonneg (fun _ ↦ hK) e)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (erase_subset x Λ)
      fun _ _ _ ↦ quickEvalHt_trail_nonneg (fun _ ↦ hK) _ _ _).trans ?_
    exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hq))

theorem terminal_sum_bound {Λ : Finset Site} {K : ℝ} (hK : 0 ≤ K)
    (ht : 5 * Real.tanh K < 1) {x : Site} (hx : x ∈ Λ) :
    ∑ y ∈ Λ, quickEvalHt_trail (Λ.erase y) (fun _ ↦ K) (bonds Λ) x ≤
      1 + 6 * Real.tanh K / (1 - 5 * Real.tanh K) := by
  have ht' : 0 ≤ Real.tanh K := quickEvalHt_t_nonneg (fun _ ↦ hK) (0, true)
  have hp := sub_pos.mpr ht
  let q := Real.tanh K / (1 - 5 * Real.tanh K)
  have hq : 0 ≤ q := div_nonneg ht' hp.le
  have he : Real.tanh K * (1 + 5 * q) = q := by
    have hc : q * (1 - 5 * Real.tanh K) = Real.tanh K := div_mul_cancel₀ _ hp.ne'
    linarith
  rw [mul_div_assoc]
  refine (terminal_sum hK hq he.le _ (Finset.Subset.refl _) x hx).trans ?_
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast directions_card (bonds Λ) x) hq)

/-- The geometric bound survives exhaustion by cubes. -/
theorem hot_susceptibility {K : ℝ} (hK : 0 ≤ K) (ht : 5 * Real.tanh K < 1) :
    Summable (twoPoint K) ∧ susceptibility K ≤ 1 + 6 * Real.tanh K / (1 - 5 * Real.tanh K) := by
  have hs (F : Finset Site) :
      ∑ u ∈ F, twoPoint K u ≤ 1 + 6 * Real.tanh K / (1 - 5 * Real.tanh K) := by
    obtain ⟨n₀, hn₀⟩ := exists_subset_cube F
    refine le_of_tendsto (suscCube_tendsto_sum hK F) ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    have h0 : (0 : Site) ∈ cube n := mem_cube_iff_abs_le.2 fun d ↦ by simp
    refine (suscCube_sum_le hK (hn₀.trans (cube_subset_cube hn))).trans ?_
    refine le_trans ?_ (terminal_sum_bound hK ht h0)
    unfold suscCube
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [gibbs_pin h0 hy]
    exact quickEvalHt_gibbs_le_trail (K := fun _ ↦ K) (fun _ ↦ hK) _ _ _
  exact ⟨summable_of_sum_le (twoPoint_nonneg K hK) hs,
    Real.tsum_le_of_sum_le (twoPoint_nonneg K hK) hs⟩

/-- For coupling at most `1/6`, the path bound contributes at most `7h`. -/
theorem magnetization_hot {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hK : couplingOf y ≤ 1 / 6) (hh : 0 < h) :
    magnetization y h ≤ Real.tanh h *
      (1 + 6 * Real.tanh (couplingOf y) / (1 - 5 * Real.tanh (couplingOf y))) ∧
    Real.tanh h * (1 + 6 * Real.tanh (couplingOf y) / (1 - 5 * Real.tanh (couplingOf y))) ≤
      7 * h := by
  have hk : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  have hkt : Real.tanh (couplingOf y) ≤ 1 / 6 := by
    rcases hk.eq_or_lt with h0 | hp
    · rw [← h0, Real.tanh_zero]; norm_num
    · exact ((tanh_bounds hp (by linarith)).2).trans hK
  have ht : 5 * Real.tanh (couplingOf y) < 1 := by linarith
  have hn : 0 ≤ Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_pos_iff.mpr hh).le (Real.cosh_pos h).le
  constructor
  · obtain ⟨hs, hχ⟩ := hot_susceptibility hk ht
    rw [chP_aux_magnetization_eq y hy.1 hy.2]
    exact (suscLe_aux_mag_le hk hs hh).trans (mul_le_mul_of_nonneg_left hχ hn)
  · have hsmall : Real.tanh h ≤ h := by
      rcases le_total h 1 with h₁ | h₁
      · exact (tanh_bounds hh h₁).2
      · exact (Real.tanh_lt_one h).le.trans h₁
    rw [mul_comm (7 : ℝ)]
    refine (mul_le_mul_of_nonneg_left ?_ hn).trans (mul_le_mul_of_nonneg_right hsmall
      (by norm_num : (0 : ℝ) ≤ 7))
    have : 6 * Real.tanh (couplingOf y) / (1 - 5 * Real.tanh (couplingOf y)) ≤ 6 :=
      (div_le_iff₀ (sub_pos.mpr ht)).2 (by linarith)
    linarith

/-- With the Appendix A normalization the same constant seven works. -/
theorem hot_field_seven {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hK : couplingOf y ≤ 1 / 6) (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    magnetization y h - spontaneousMag y ≤ 7 * fieldRate h := by
  obtain ⟨hbound, hseven⟩ := magnetization_hot hy hK hh.1
  rw [chA_aux_spontaneousMag y hy.1 hy.2]
  exact (sub_le_self _ (spontaneousMagnetization_nonneg _)).trans
    ((hbound.trans hseven).trans (mul_le_mul_of_nonneg_left (field_le_fieldRate hh) (by norm_num)))

/-- Uniform field-response rate for all `0 ≤ K ≤ 1/6`. -/
theorem hot_field : ∃ A : ℝ, 0 < A ∧ ∀ y ∈ Set.Ioc (0 : ℝ) 1, couplingOf y ≤ 1 / 6 →
    ∀ h ∈ Set.Ioc (0 : ℝ) 1, magnetization y h - spontaneousMag y ≤ A * fieldRate h :=
  ⟨7, by norm_num, fun _ hy hK _ hh ↦ hot_field_seven hy hK hh⟩

end Magnetization
