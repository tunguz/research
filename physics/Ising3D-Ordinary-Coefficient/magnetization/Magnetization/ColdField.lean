import Magnetization.CurrentTorus
import Magnetization.Infrared

/-!
# The constant mode along a dyadic exhaustion

The LLQS infrared flow is available on tori of dyadic side length.
Convergence of the full finite-volume susceptibility at fixed positive
field gives convergence on this subsequence and makes the variance
of the spatial average vanish.
-/

namespace Magnetization

open Finset Filter Topology

/-- Every shell path lies in the cube, so one inverse-distance estimate
works for the indicator of the cube and for every empirical measure. -/
private theorem connections_of_torus {K C h ε : ℝ} (hK : 0 < K)
    (hC : 10000 ≤ K * C) (hh : 0 < h)
    {N k R : ℕ} (hL : 2 * (N + 2) = 2 ^ k) (hR : 4 * R < 2 * (N + 2))
    (he₁ : ((cube R).card : ℝ)^2 * (deriv (torusMag K N) h / ((2 * (N+2) : ℕ) : ℝ)^3) ≤ ε)
    (he₂ : deriv (torusMag K N) h / ((2 * (N+2) : ℕ) : ℝ)^3 ≤ ε) :
    Nonempty (Connections C h (torusMag K N h) (deriv (torusMag K N) h) ε R) := by
  obtain ⟨a, ha⟩ := current_torus hK.le hh.le hR
  refine ⟨{
    toCurrentData := a
    G := flowKernel C
    decay := fun _ _ => le_rfl
    infrared_cube := ?_
    infrared_path := ?_
  }⟩
  · rw [ha]
    exact (infrared hK hC h hL hR (cube R) id (fun i hi => hi)).trans (add_le_add_right he₁ _)
  · intro i
    have hp (j : ℕ) (hj : j ∈ range (R+1)) : a.x i j ∈ cube R := by
      rw [cube_mem_norm, ← dist_zero_right, a.shell i j hj]
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    rw [a.variance i, ha]
    have hx := infrared hK hC h hL hR _ _ hp
    rw [card_range, Nat.cast_add, Nat.cast_one] at hx
    refine (div_le_div_of_nonneg_right hx (by positivity : 0 ≤ ((R:ℝ)+1)^2)).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (by positivity : ((R:ℝ)+1)^2 ≠ 0)]
    exact add_le_add_right he₂ _

private def dyadic (k : ℕ) : ℕ := 2 ^ (k+1) - 2

private theorem dyadic_side (k : ℕ) : 2 * (dyadic k + 2) = 2 ^ (k+2) := by
  have h : 2 ≤ 2 ^ (k+1) := by have := Nat.lt_two_pow_self (n := k+1); omega
  rw [dyadic, Nat.sub_add_cancel h, pow_succ 2 (k+1), mul_comm]

private theorem dyadic_atTop : Tendsto dyadic atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro k
  change k ≤ dyadic k
  unfold dyadic
  have := Nat.lt_two_pow_self (n := k+1)
  omega

private theorem eventually_connections {K C h χ : ℝ} (hK : 0 < K)
    (hC : 10000 ≤ K * C) (hh : 0 < h)
    (hχ : Tendsto (fun N => deriv (torusMag K N) h) atTop (𝓝 χ)) (R : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, Nonempty (Connections C h (torusMag K (dyadic k) h)
      (deriv (torusMag K (dyadic k)) h) ε R) := by
  intro ε hε
  have hside : Tendsto (fun N : ℕ => 2 * (N+2)) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro N; change N ≤ 2 * (N+2); omega) tendsto_id
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hside
  have he : Tendsto (fun N => deriv (torusMag K N) h / ((2*(N+2) : ℕ) : ℝ)^3)
      atTop (𝓝 0) := hχ.div_atTop (hd.atTop_pow₀ (by decide : 3 ≠ 0))
  have hc := he.const_mul (((cube R).card : ℝ)^2)
  rw [mul_zero] at hc
  filter_upwards [dyadic_atTop.eventually (he.eventually (gt_mem_nhds hε)),
    dyadic_atTop.eventually (hc.eventually (gt_mem_nhds hε)),
    dyadic_atTop.eventually (hside.eventually (eventually_gt_atTop (4*R)))] with k h₂ h₁ hr
  exact connections_of_torus hK hC hh (dyadic_side k) hr (le_of_lt h₁) (le_of_lt h₂)

/-- The two terms retain their inverse-coupling and inverse-square-root
dependence for every strictly positive coupling. -/
theorem limiting_susceptibility_precise {K h χ : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hχ : Tendsto (fun N => deriv (torusMag K N) h) atTop (𝓝 χ))
    (R : ℕ) (hR : 0 < R) :
    h * χ ≤ h * (1000 * (10000 / K) * (R : ℝ)^2) +
      Real.sqrt (10000 / K * (4 * (Real.log (Real.exp 1 * R) / R))) := by
  have hm (k : ℕ) := torusMag_pos hK.le hh (dyadic k)
  exact susceptibility_of_connections_precise (by positivity) hh hm (hχ.comp dyadic_atTop)
    R hR (eventually_connections hK (by rw [mul_div_cancel₀ _ hK.ne']) hh hχ R)

/-- The short–long bound for a susceptibility obtained as the limit of
the finite susceptibilities. -/
theorem limiting_susceptibility {K h χ : ℝ} (hK : 1 / 6 ≤ K) (hh : 0 < h)
    (hχ : Tendsto (fun N => deriv (torusMag K N) h) atTop (𝓝 χ))
    (R : ℕ) (hR : 0 < R) :
    h * χ ≤ 1000 * 60000 * (h * (R : ℝ)^2 + Real.sqrt (Real.log (Real.exp 1 * R) / R)) := by
  have hm (k : ℕ) := torusMag_pos (show 0 ≤ K by linarith) hh (dyadic k)
  refine susceptibility_of_connections (by norm_num : (1:ℝ) ≤ 60000) hh hm
    (hχ.comp dyadic_atTop) R hR ?_
  exact eventually_connections (by linarith : 0 < K) (by linarith) hh hχ R

end Magnetization
