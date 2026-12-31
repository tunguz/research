import Turns.ReversalDecayPressure

/-!
# Returning from the expansion at infinity to the Taylor coefficients

The inverse-coordinate test vanishes after substitution. Uniform decay
allows one finite truncation for all inverse-coordinate degrees. After
reduction, a proper fraction whose infinity expansion vanishes is zero,
which transfers the same bound to every Taylor coefficient.
-/
noncomputable section
namespace Turns.Decay.PoleGroup
open scoped PowerSeries Polynomial
open Polynomial Filter Topology

variable {R K : Type*} [CommRing R] [Nontrivial R] (G : PoleGroup R)

theorem test_scale {a : R⟦X⟧} (ha : a ∈ G.split.left) (b : R) :
    PowerSeries.C b * a ∈ G.split.left ∧
    G.test (PowerSeries.C b * a) = PowerSeries.C b * G.test a := by
  obtain ⟨A,hA,p,hp,hd,he⟩ := G.test_left ha
  have hd' : (C b * p).degree < A.degree := by
    apply lt_of_le_of_lt _ hd
    exact (degree_mul_le (C b) p).trans (by simpa using add_le_add_left (degree_C_le (a := b)) p.degree)
  have hp' : Decay.Proper A (PowerSeries.C b * a) :=
    ⟨C b * p,by rw [mul_assoc,hp,coe_mul,coe_C],hd'⟩
  have hl := G.left_iff.mpr ⟨_,hA,hp'⟩
  refine ⟨hl,G.test_unique (G.split.lmem hl) ?_⟩
  rw [Test,G.part_left hl]
  refine ⟨A,hA,C b * p,by rw [mul_assoc,hp,coe_mul,coe_C],hd',?_⟩
  rw [mul_assoc,he,reflect_C_mul,coe_mul,coe_C]

variable [NormedField K] [IsUltrametricDist K]
    (φ : R →+* K) (hφ : ∀ x, ‖φ x‖ ≤ 1)

include hφ in
theorem at_zero_of_infinity {c : R} (hc : ‖φ c‖ < 1)
    {a : ℕ → R⟦X⟧} (ha : ∀ i, a i ∈ G.split.left)
    (h : ∀ j, HasSum (fun i => (φ c)^i * φ (PowerSeries.coeff j (G.test (a i)))) 0)
    (n : ℕ) : HasSum (fun i => (φ c)^i * φ (PowerSeries.coeff n (a i))) 0 := by
  let b (i : ℕ) := PowerSeries.C (c^i) * a i
  have hb (i) : b i ∈ G.split.left := (G.test_scale (ha i) _).1
  have eq (i j) : φ (PowerSeries.coeff j (G.test (b i))) =
      (φ c)^i * φ (PowerSeries.coeff j (G.test (a i))) := by
    dsimp only [b]
    rw [(G.test_scale (ha i) _).2,PowerSeries.coeff_C_mul,map_mul,map_pow]
  have hu (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in cofinite, ∀ j,
      ‖φ (PowerSeries.coeff j (G.test (b i)))‖ < ε := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg (φ c)) hc).eventually (gt_mem_nhds he)] with i hi
    intro j
    rw [eq,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hφ _)).trans_lt hi
  have hs (j) : HasSum (fun i => φ (PowerSeries.coeff j (G.test (b i)))) 0 :=
    (h j).congr_fun (fun i => eq i j)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [approximate φ hφ hu hs he] with s hx
  have hf : PowerSeries.map (Ideal.Quotient.mk (tolerance φ hφ he))
      (G.test (∑ i ∈ s, b i)) = 0 := by
    ext j
    rw [PowerSeries.coeff_map,map_zero,Ideal.Quotient.eq_zero_iff_mem,
      G.test_sum (fun i _ => G.split.lmem (hb i))]
    change ‖φ _‖ < ε
    simpa only [zero_sub,norm_neg] using hx j
  have hl : (∑ i ∈ s, b i) ∈ G.split.left := G.split.left.sum_mem fun i _ => hb i
  have hp := (G.test_zero_iff (G.split.lmem hl) _).mpr hf
  rw [G.part_left hl] at hp
  have hz : PowerSeries.coeff n (∑ i ∈ s, b i) ∈ tolerance φ hφ he := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,← PowerSeries.coeff_map,hp,map_zero]
  change ‖φ _‖ < ε at hz
  rw [dist_zero_right]
  simp only [b,map_sum,PowerSeries.coeff_C_mul,map_mul] at hz
  simpa only [map_pow] using hz

open PowerSeries

include hφ in
/-- Equality to the scaled pressure in every positive row forces the
evaluated proper factor minus one to be zero in every Taylor degree. -/
theorem taylor_zero_of_pressure [CharZero K] [CompleteSpace K]
    (hr : ∀ x : K, ‖x‖ ≤ 1 → x ∈ φ.range)
    {c : K} (hc : ‖c‖ < 1) (h₃ : ‖(3:K)‖ < 1)
    {Z : R⟦X⟧⟦X⟧} (h₀ : constantCoeff Z = 1) (hZ : ∀ i, coeff (i+1) Z ∈ G.split.ambient)
    (Q : K) {y : K} (hy : ‖y‖ < 1)
    (hs : ∀ n : ℕ, 0 < n → HasSum (fun i : ℕ => c^i * coeff n
      (coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z))))
      (Q * (Pressure.coeff (2*n) : K) * y^n)) (j : ℕ) :
    HasSum (fun i => c^i * φ (coeff j (coeff i (PowerSeries.X * G.split.A Z)))) 0 := by
  obtain ⟨c,rfl⟩ := hr c hc.le
  refine G.at_zero_of_infinity φ hφ hc (a := fun i => coeff i (PowerSeries.X * G.split.A Z))
    ?_ (G.factor_zero_of_pressure φ hφ hr hc h₃ h₀ hZ Q hy hs) j
  rintro (_|i)
  · simp
  rw [coeff_succ_X_mul]
  exact (G.split.factors_mem hZ i).1

end Turns.Decay.PoleGroup
