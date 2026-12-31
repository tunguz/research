import Turns.ReversalDecayClear
import Turns.ReversalProjectionCombined
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Specialization to a decaying pressure logarithm

A pressure identity in positive Taylor degrees suffices. The unrestricted
constant coefficient is assigned its actual convergent sum after clearing.
-/

noncomputable section
namespace Turns.Decay.PoleGroup
open PowerSeries Filter Topology

variable {R K : Type*} [CommRing R] [Nontrivial R]
    [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
    (G : PoleGroup R) (φ : R →+* K)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) (hr : ∀ x : K, ‖x‖ ≤ 1 → x ∈ φ.range)
    {c : K} (hc : ‖c‖ < 1) (h₃ : ‖(3:K)‖ < 1)
    {Z : R⟦X⟧⟦X⟧} (h₀ : constantCoeff Z = 1) (hZ : ∀ i, coeff (i+1) Z ∈ G.split.ambient)

include hφ hr hc h₃ h₀ hZ

theorem factor_zero_of_decay {L : ℕ → K}
    (hs : ∀ n, 0 < n → HasSum (fun i : ℕ => c^i * coeff n
      (coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z)))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) (j : ℕ) :
    HasSum (fun i => c^i * φ (coeff j (G.test (coeff i (X * G.split.A Z))))) 0 := by
  obtain ⟨D,hD,z,hz,hl,hu⟩ := G.cleared_log φ hφ hr hc h₃ h₀ hZ
  have htr : Tendsto (fun i => φ (coeff 0 (z i))) cofinite (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hu ε he] with i hi
    rw [dist_zero_right]
    exact hi 0
  obtain ⟨l,hl'⟩ := (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr htr
  let M := fun n => if n = 0 then l else D * L n
  have hm (n : ℕ) : HasSum (fun i => φ (coeff n (z i))) (M n) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simpa [M] using hl'
    rw [show M n = D * L n from ite_eq_right hn.ne']
    refine ((hs n hn).mul_left D).congr_fun fun i => ?_
    rw [← coeff_map,hl,coeff_smul,smul_eq_mul,mul_assoc]
  have hmd : Tendsto M atTop (𝓝 0) := by
    have ht := hd.const_mul D
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (ite_eq_right hn.ne').symm
  exact G.evaluated_factor_zero φ hφ hc hD h₀ hZ hz hl hu hm hmd j

theorem factor_zero_of_pressure (Q : K) {y : K} (hy : ‖y‖ < 1)
    (hs : ∀ n : ℕ, 0 < n → HasSum (fun i : ℕ => c^i * coeff n
      (coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z))))
      (Q * (Pressure.coeff (2*n) : K) * y^n)) (j : ℕ) :
    HasSum (fun i => c^i * φ (coeff j (G.test (coeff i (X * G.split.A Z))))) 0 :=
  G.factor_zero_of_decay φ hφ hr hc h₃ h₀ hZ hs (scaled_pressure_even Q hy h₃) j

/-- Equivalent positive-degree hypothesis in terms of the Euler rows.
Cancellation takes place in the field before reduction. -/
theorem factor_zero_of_traces (Q : K) {y : K} (hy : ‖y‖ < 1)
    (hs : ∀ n : ℕ, 0 < n → HasSum (fun i : ℕ => c^i * ((n : K) * coeff n
      (coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z)))))
      (Q * (Pressure.z (2*n) : K) * y^n)) (j : ℕ) :
    HasSum (fun i => c^i * φ (coeff j (G.test (coeff i (X * G.split.A Z))))) 0 := by
  refine G.factor_zero_of_pressure φ hφ hr hc h₃ h₀ hZ (Q/6) hy ?_ j
  intro n hn
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hz : (Pressure.V (2*n) : K) = (↑(2*n : ℕ) : K) * (Pressure.coeff (2*n) : K) := by
    exact_mod_cast Pressure.V_cast (2*n)
  rw [Pressure.V,Int.cast_mul,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] at hz
  have he : (n : K)⁻¹ * (Q * (Pressure.z (2*n) : K) * y^n) =
      Q/6 * (Pressure.coeff (2*n) : K) * y^n := by
    field_simp
    linear_combination Q * y^n * hz/2
  rw [← he]
  refine ((hs n hn).mul_left (n : K)⁻¹).congr_fun fun i => ?_
  rw [mul_left_comm,inv_mul_cancel_left₀ hn']

end Turns.Decay.PoleGroup
