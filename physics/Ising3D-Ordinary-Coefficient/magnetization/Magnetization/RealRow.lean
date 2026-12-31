import Magnetization.Model
import Magnetization.TorusHalf
import Magnetization.PhaseLimit
import Magnetization.RowKernel
import Ising.PaperII.Results.Pressure.IntervalUniqueness

/-!
# The real row estimate for the cubic Ising model

The finite phase comparison passes to the LLQS Lee–Yang measure by
stabilization of each Fourier coefficient. The lower bound for all
phases then gives the uniform component, so that a positive residual
can be used in the kernel comparison.
-/

open MeasureTheory Filter Topology IsingGalois Ising3D
noncomputable section
namespace Magnetization

/-- At fixed positive field the torus response tends to the bulk
Poisson convolution at every phase. -/
theorem torus_phase_convergence (K : ℝ) (hK : 0 ≤ K) {u : ℝ} (hu : 0 < u)
    (hu1 : u < 1) (z : Circle) :
    Tendsto (fun L : ℕ ↦ p2H_prho (L+1) K ((1-u)/(1+u)) (z:ℂ).arg) atTop
      (𝓝 (∫ w, poisson u z w ∂(exAG_mu K))) := by
  have hr : 0 < (1-u)/(1+u) := div_pos (sub_pos.mpr hu1) (by positivity)
  have hr1 : (1-u)/(1+u) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let V := fun L : ℕ ↦ ((↑(L+1 : ℕ)) : ℝ)^3
  let T := fun L : ℕ ↦ p2H_HR (L+1) K
  have hV : ∀ L, 0 < V L := fun L ↦ by unfold V; positivity
  have h0 : ∀ L, T L 0 = 0 := fun L ↦ by unfold T; rw [p2H_HR, p2B_H_zero]
  obtain ⟨_, hinv, hcos⟩ := exAG_mu_spec K hK
  have hstable : ∀ m : ℕ, ∀ᶠ L in atTop, -T L (m+1) / V L =
      ∫ w : Circle, ((w : ℂ) ^ (m+1)).re ∂(exAG_mu K) := by
    intro m
    filter_upwards [eventually_ge_atTop (2 * (m+1))] with L hL
    have hL0 := (hV L).ne'
    unfold T V
    unfold V at hL0
    rw [(p2H_HR_eq (L+1) K (m+1)).2, neg_neg, exAH_torus_stab (m+1) (L+1)
      (by omega) (by omega), exAH_aeval_map_int, exAH_q_eval, hcos _ (by omega)]
    field_simp
  have hp := phase_limit hinv hV h0 (fun L m ↦ p2H_HR_abs_le (L+1) K hK m) hstable hu hu1 z
  exact hp.congr fun L ↦ (p2H_prho_tsum (L+1) K hK _ hr.le hr1 (z:ℂ).arg).symm

/-- In the bulk, the real-part minimum is attained at the positive
activity and is bounded below by the spontaneous magnetization. -/
theorem phase_minimum (K : ℝ) (hK : 0 ≤ K) {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (z : Circle) :
    spontaneousMagnetization K ≤ ∫ w, poisson u z w ∂(exAG_mu K) := by
  have hh := Real.artanh_pos ⟨hu, hu1⟩
  have ht := Real.tanh_artanh ⟨by linarith, hu1⟩
  have hmono : MonotoneOn (exAG_mag K) (Set.Ioi 0) :=
    ((exAG_pressure_convex _).subset (Set.subset_univ _) (convex_Ioi 0)).monotoneOn_deriv
      fun x hx ↦ (exAG_mag_hasDerivAt _ hK x hx).differentiableAt
  calc
    _ ≤ exAG_mag K (Real.artanh u) := by
      refine le_of_tendsto (exAG_mag_tendsto K hK) ?_
      filter_upwards [Ioo_mem_nhdsGT hh] with h' hh'
      exact hmono hh'.1 hh hh'.2.le
    _ = ∫ w, poisson u 1 w ∂(exAG_mu K) := by
      rewrite [phase_at_one, (exAG_mag_formula K hK _ hh).2, ht]
      rfl
    _ ≤ _ := by
      refine le_of_tendsto_of_tendsto (torus_phase_convergence K hK hu hu1 1)
        (torus_phase_convergence K hK hu hu1 z) ?_
      filter_upwards [eventually_ge_atTop 2] with L hL
      rw [Circle.coe_one, Complex.arg_one]
      exact torus_half_plane K hK (L+1) (by omega) _
        (div_pos (sub_pos.mpr hu1) (by positivity))
        ((div_lt_one (by positivity)).mpr (by linarith)) _

/-- The infinite-volume Lee–Yang measure contains a component of uniform
angular density equal to the spontaneous magnetization. -/
theorem uniformPhase_le_ising {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ENNReal.ofReal (spontaneousMag y) • uniformPhase ≤ exAG_mu (p2F_K y) := by
  rw [chA_aux_spontaneousMag y hy hy1]
  exact uniformPhase_le_of_poisson tendsto_const_nhds fun _ hu hu1 z ↦
    phase_minimum _ (p2F_K_nonneg y ⟨hy, hy1⟩) hu hu1 z

/-- Folding the circle comparison gives precisely the arcsine component
of the measure used in LLQS's resolvent formula. -/
theorem reference_le_ising {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    ENNReal.ofReal (spontaneousMag y) • reference ≤ exAG_nu (p2F_K y) := by
  have hm : Measurable fold := by unfold fold; fun_prop
  have h := Measure.map_mono (uniformPhase_le_ising hy hy1) hm
  rw [Measure.map_smul _ hm.aemeasurable, uniformPhase_map] at h
  exact h

theorem eval_row_moment (n : ℕ) (y : ℝ) :
    (row n).eval y = moment n y / rowMass n := by
  rw [eval_row, central, moment, rowMass, Nat.centralBinom_eq_two_mul_choose, div_pow]
  have h4 : (4:ℝ)^n ≠ 0 := by positivity
  have hchoose : ((Nat.choose (2*n) n : ℕ):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp

theorem eval_row_integral {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) {n : ℕ} (hn : 0 < n) :
    (row n).eval y = (∫ x, x ^ n ∂(exAG_nu (p2F_K y))) / rowMass n := by
  rw [eval_row_moment, chP_aux_moment_eq n hn y hy,
    exAG_nu_moment _ (p2F_K_nonneg y ⟨hy, hy1⟩)]

/-- Section 3, real row comparison. The constant eight works simultaneously
at every positive temperature parameter and every order. -/
theorem real_row_bound {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) {n : ℕ} (hn : 0 < n) :
    0 ≤ (row n).eval y - M y ∧ (row n).eval y - M y ≤
      8 * (magnetization y (1 / Real.sqrt n) - spontaneousMag y) := by
  have hm : 0 ≤ spontaneousMag y := by
    rw [chA_aux_spontaneousMag y hy hy1]
    exact spontaneousMagnetization_nonneg _
  have hK := p2F_K_nonneg y ⟨hy, hy1⟩
  rw [eval_row_integral hy hy1 hn, M, ite_eq_right hy.ne', chP_aux_magnetization_eq y hy hy1,
    (exAG_mag_formula _ hK (1 / Real.sqrt n) (by positivity)).2]
  exact row_integral_bound hn hm (exAG_nu_support _) (reference_le_ising hy hy1)

end Magnetization
