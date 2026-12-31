import Turns.AxisWalk
import Turns.UnitParity
import Turns.WalkBlock

/-! # Uniform axis turns with two upper triangular channels

For shared straight diagonal and zero reversal diagonal, the scalar layers
have the same projected logarithm when their three elementary symmetric
invariants and their triangle invariant agree. Odd moments vanish by lattice
parity. The two layers therefore have equal moments at every positive degree.
-/

noncomputable section
namespace Turns.Axis

open Walk PowerSeries

/-- The six scalar turns of a single diagonal layer, in order 12, 23, 31, 21, 32, 13. -/
structure Layer where
  u : ℂ
  v : ℂ
  w : ℂ
  x : ℂ
  y : ℂ
  z : ℂ

def Layer.channel (L : Layer) (a : ℂ) (s : ℚ) : Blocks ℂ :=
  rule (a • 1) 0 (axisTurns .uniform s (L.u • 1) (L.v • 1) (L.w • 1)
    (L.x • 1) (L.y • 1) (L.z • 1))

def Layer.assignment (L : Layer) (a : ℂ) : Var → ℂ :=
  axisAssignment a (L.v * L.y) (L.w * L.z) (L.u * L.x)
    (L.u * L.v * L.w + L.z * L.y * L.x) .uniform

private theorem layer_map_log {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f : R →+* S) (P : R⟦X⟧) (h : constantCoeff P = 1) :
    PowerSeries.map f (logOf P) = logOf (PowerSeries.map f P) := by
  have hs : HasSubst (P - 1) := .of_constantCoeff_zero' (by simp [h])
  rw [logOf_eq, logOf_eq, ← map_one (PowerSeries.map f), ← map_sub]
  exact (map_subst (h := f) hs (log R)).trans (by rw [PowerSeries.map_log]; rfl)

private theorem projected (T : Blocks ℂ) (n : ℕ) :
    coeff n (ctLogDet T) =
      project (coeff n (logOf (PowerSeries.map nest (LogDet.detSeries (symbol T))))) := by
  rw [← layer_map_log _ _ (LogDet.constantCoeff_detSeries _), coeff_map, project_nest,
    ctLogDet, coeff_mk]

/-- The projected logarithm depends on the layer only through its invariants. -/
theorem Layer.projected (L : Layer) (a : ℂ) (s : ℚ) (j : ℕ) :
    coeff (2*j) (ctLogDet (L.channel a s)) =
      2 * MvPolynomial.aeval (L.assignment a) (groupedLog .uniform s (2*j)) := by
  rw [Turns.Axis.projected, channel, determinant_scalar, det_fourierScalar]
  exact project_log_determinant a (L.v * L.y) (L.w * L.z) (L.u * L.x)
    (L.u * L.v * L.w + L.z * L.y * L.x) .uniform s j

theorem Layer.moments {L M : Layer} {a : ℂ} (s : ℚ)
    (he : L.assignment a = M.assignment a) (n : ℕ) (hn : 0 < n) :
    moment (L.channel a s) n = moment (M.channel a s) n := by
  by_cases ho : n % 2 = 1
  · rw [Unit.moment_odd _ _ ho, Unit.moment_odd _ _ ho]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨j,hj⟩ : ∃ j, k + 1 = 2*j := ⟨(k+1)/2, by omega⟩
  apply neg_injective
  rw [← ct_mul, ← ct_mul, hj, L.projected, M.projected, he]

private theorem lower_walk (T : Blocks ℂ) (ht : ∀ r q, T r q 1 0 = 0)
    (n : ℕ) (r q : Ray) (p : Site) : walks T n (r, 1) (q, 0) p = 0 := by
  induction n generalizing r p with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, ht, ih]

private theorem channel_walk (T U : Blocks ℂ) (ht : ∀ r q, T r q 1 0 = 0) (l : Fin 2)
    (hu : ∀ r q i j, U r q i j = if i = j then T r q l l else 0)
    (n : ℕ) (r q : Ray) (p : Site) (i : Fin 2) :
    walks U n (r, i) (q, i) p = walks T n (r, l) (q, l) p := by
  induction n generalizing r p with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks, walks, Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w _
    simp only [hu, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ih]
    fin_cases l <;> simp [Fin.sum_univ_two, lower_walk T ht, ht]

/-- An upper triangular walk splits into its two scalar channels.
Each scalar model repeats its channel on both diagonal entries. -/
theorem moment_channels (T U V : Blocks ℂ) (ht : ∀ r q, T r q 1 0 = 0)
    (hu : ∀ r q i j, U r q i j = if i = j then T r q 0 0 else 0)
    (hv : ∀ r q i j, V r q i j = if i = j then T r q 1 1 else 0) (n : ℕ) :
    2 * moment T n = moment U n + moment V n := by
  simp only [moment_walks, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fin.sum_univ_two]
  simp only [channel_walk T U ht 0 hu, channel_walk T V ht 1 hv]
  rw [two_mul, two_mul]
  ac_rfl


/-- Equal axis invariants suffice even if the diagonal scalar layers have
different turn weights. No condition is imposed on the upper right entries. -/
theorem Excluded.walk_triangular {s : ℚ} (h : Excluded .uniform s 18)
    (a μ : ℂ) (L M : Layer) (T : Blocks ℂ) (ht : ∀ r q, T r q 1 0 = 0)
    (hu : ∀ r q, L.channel a s r q = T r q 0 0 • (1 : Pair ℂ))
    (hv : ∀ r q, M.channel a s r q = T r q 1 1 • (1 : Pair ℂ))
    (he : L.assignment a = M.assignment a) : ¬ Through 18 μ T := by
  intro hT
  have hh : Through 18 μ (L.channel a s) := by
    intro n hn hN
    have hsum := moment_channels T (L.channel a s) (M.channel a s) ht
      (by intro r q i j; rw [hu]; by_cases hij : i = j <;> simp [hij])
      (by intro r q i j; rw [hv]; by_cases hij : i = j <;> simp [hij]) n
    rw [← Layer.moments s he n hn, ← two_mul] at hsum
    rw [← mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsum]
    exact hT n hn hN
  have h0 := h.walk_scalar (by decide) a 0 L.u L.v L.w L.x L.y L.z μ
  rw [zero_smul] at h0
  exact h0 hh

end Turns.Axis
end
