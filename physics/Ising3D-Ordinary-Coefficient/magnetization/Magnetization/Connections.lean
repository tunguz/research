import Magnetization.Hellinger
import Magnetization.Shells
import Magnetization.Displacements
import Magnetization.Field

/-!
# Current decomposition and the short- and long-connection estimate

The input is finite-volume information at fixed radius. A common kernel
bounds two quadratic forms up to a tolerance `ε` that covers the constant
Fourier mode in both variance bounds. The volume goes to infinity before
this tolerance is removed.
-/

open Filter Topology

namespace Magnetization

/-- A finite decomposition at the given field, radius, magnetization and
susceptibility. The long part is indexed by the positive-weight pairs
`(j,T)` from Appendix A. The sites on a shell are represented by their
integer lifts when the side of the torus exceeds four radii. -/
structure CurrentData (h m χ : ℝ) (R : ℕ) where
  Γ : (Fin 3 → ℤ) → ℝ
  count : ℕ
  w : Fin count → ℝ
  D : Fin count → ℝ
  V : Fin count → ℝ
  x : Fin count → ℕ → (Fin 3 → ℤ)
  gamma_nn : ∀ d, 0 ≤ Γ d
  weight_nn : ∀ i, 0 ≤ w i
  split : χ = (∑ d ∈ cube R, Γ d) + ∑ i, w i * D i
  mass : h * ∑ i, w i ≤ m
  copies : ∀ i, TwoCopy (D i) m (V i)
  shell : ∀ i, ∀ j ∈ Finset.range (R + 1), dist (x i j) 0 = j
  variance : ∀ i, V i = (∑ j ∈ Finset.range (R + 1), ∑ k ∈ Finset.range (R + 1),
    Γ (x i j - x i k)) / ((R : ℝ) + 1) ^ 2

/-- Two estimates using an inverse-distance kernel with tolerance `ε`. -/
structure Connections (C h m χ ε : ℝ) (R : ℕ) extends CurrentData h m χ R where
  G : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ
  decay : ∀ i j, G i j ≤ C / (1 + dist i j)
  infrared_cube : (∑ i ∈ cube R, ∑ j ∈ cube R, Γ (i - j)) ≤
    (∑ i ∈ cube R, ∑ j ∈ cube R, G i j) + ε
  infrared_path : ∀ i, V i ≤ (∑ j ∈ Finset.range (R + 1), ∑ k ∈ Finset.range (R + 1),
    G (x i j) (x i k)) / ((R : ℝ) + 1) ^ 2 + ε

namespace Connections

variable {C h m χ ε : ℝ} {R : ℕ} (a : Connections C h m χ ε R)

/-- The indicator of a cube tests the contribution of nearby sites. -/
theorem short (hR : 0 < R) (hC : 0 ≤ C) (he : 0 ≤ ε) :
    (∑ d ∈ cube R, a.Γ d) ≤ 1000 * C * (R : ℝ)^2 + ε := by
  have hv : 1 ≤ ((R : ℝ) + 1)^3 := one_le_pow₀ (by simp)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((R : ℝ) + 1)^3)
  refine (cube_displacements R a.Γ a.gamma_nn).trans (a.infrared_cube.trans ?_)
  have hg : (∑ i ∈ cube R, ∑ j ∈ cube R, a.G i j) ≤
      C * ∑ i ∈ cube R, ∑ j ∈ cube R, 1 / (1 + dist i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by simpa only [← mul_div_assoc, mul_one] using a.decay i j
  calc
    _ ≤ C * (1000 * (R : ℝ)^2 * ((R : ℝ) + 1)^3) + ε * ((R : ℝ) + 1)^3 :=
      add_le_add (hg.trans (mul_le_mul_of_nonneg_left (cube_bound hR) hC))
        (le_mul_of_one_le_right he hv)
    _ = _ := by ring

/-- A path test can be chosen separately for every long connection.
The mass bound removes the magnetization factor from the variance test. -/
theorem long (hm : 0 < m) (hR : 0 < R) (hC : 0 ≤ C) (hh : 0 ≤ h) :
    h * (∑ i, a.w i * a.D i) ≤ Real.sqrt (C * (4 * (Real.log (Real.exp 1 * R) / R)) + ε) := by
  let B := Real.sqrt (C * (4 * (Real.log (Real.exp 1 * R) / R)) + ε)
  have hb (i : Fin a.count) : m * a.D i ≤ B := by
    apply ((a.copies i).bound hm.le).trans
    exact Real.sqrt_le_sqrt ((a.infrared_path i).trans (add_le_add_left
      (shell_green_bound hR hC 0 (a.x i) a.G (a.shell i)
        (fun _ _ _ _ => a.decay _ _)) ε))
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = h * (∑ i, a.w i * (m * a.D i)) := by
      rw [mul_left_comm, Finset.mul_sum]
      exact congrArg (h * ·) (Finset.sum_congr rfl fun i _ => mul_left_comm m _ _)
    _ ≤ h * (∑ i, a.w i * B) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun i _ => mul_le_mul_of_nonneg_left (hb i) (a.weight_nn i)) hh
    _ = (h * ∑ i, a.w i) * B := by rw [← Finset.sum_mul, mul_assoc]
    _ ≤ m * B := mul_le_mul_of_nonneg_right a.mass (Real.sqrt_nonneg _)

include a in
theorem bound (hm : 0 < m) (hR : 0 < R) (hC : 0 ≤ C) (hh : 0 ≤ h) (he : 0 ≤ ε) :
    h * χ ≤ h * (1000 * C * (R : ℝ)^2 + ε) +
      Real.sqrt (C * (4 * (Real.log (Real.exp 1 * R) / R)) + ε) := by
  rw [a.split, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (a.short hR hC he) hh) (a.long hm hR hC hh)

end Connections

/-- Finite-volume estimates are only needed eventually for each fixed
field and integer radius. Convergence of susceptibilities then suffices. -/
theorem susceptibility_of_connections_precise {C h χ : ℝ} {mN χN : ℕ → ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hm : ∀ N, 0 < mN N) (hχ : Tendsto χN atTop (𝓝 χ))
    (R : ℕ) (hR : 0 < R)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Nonempty (Connections C h (mN N) (χN N) ε R)) :
    h * χ ≤ h * (1000 * C * (R : ℝ)^2) +
      Real.sqrt (C * (4 * (Real.log (Real.exp 1 * R) / R))) := by
  let L := Real.log (Real.exp 1 * R) / R
  have ht : Tendsto (fun ε : ℝ => h * (1000 * C * (R : ℝ)^2 + ε) +
      Real.sqrt (C * (4 * L) + ε)) (𝓝[>] 0)
      (𝓝 (h * (1000 * C * (R : ℝ)^2) + Real.sqrt (C * (4 * L)))) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using
      (((he.const_add (1000 * C * (R : ℝ)^2)).const_mul h).add
        (he.const_add (C * (4 * L))).sqrt)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply le_of_tendsto (hχ.const_mul h)
  filter_upwards [ha ε hε] with N hN
  obtain ⟨a⟩ := hN
  exact a.bound (hm N) hR hC hh.le (le_of_lt hε)

/-- A single coefficient for the short and the long terms. -/
theorem susceptibility_of_connections {C h χ : ℝ} {mN χN : ℕ → ℝ}
    (hC : 1 ≤ C) (hh : 0 < h) (hm : ∀ N, 0 < mN N) (hχ : Tendsto χN atTop (𝓝 χ))
    (R : ℕ) (hR : 0 < R)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Nonempty (Connections C h (mN N) (χN N) ε R)) :
    h * χ ≤ 1000 * C * (h * (R : ℝ)^2 + Real.sqrt (Real.log (Real.exp 1 * R) / R)) := by
  have hC0 : 0 ≤ C := by linarith
  let L := Real.log (Real.exp 1 * R) / R
  have hu := susceptibility_of_connections_precise hC0 hh hm hχ R hR ha
  have hs : Real.sqrt (C * (4 * L)) ≤ 1000 * C * Real.sqrt L := by
    rw [Real.sqrt_mul hC0, Real.sqrt_mul (by norm_num)]
    have ht : Real.sqrt C ≤ C := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hC (by norm_num : (1 : ℝ)/2 ≤ 1)).trans_eq
        (Real.rpow_one C)
    rw [show Real.sqrt 4 = 2 by norm_num, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg L)
  refine hu.trans ?_
  change _ ≤ 1000 * C * (h * (R : ℝ)^2 + Real.sqrt L)
  linarith only [hs]

end Magnetization
