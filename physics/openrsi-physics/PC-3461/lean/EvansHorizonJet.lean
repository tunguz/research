import EvansHorizon

/-! First subleading ingoing coefficient at s = 7/5 and regularity
conditions on the constant and linear radial coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace PC3461.Evans.Horizon

/-- The momentum rows of M₁, written out from the exact radial coefficients
in kerr_evans/exact.py before the constant diagonal similarity. -/
def lower (k : ℝ) (q p : Ten) : Ten :=
  let r := Real.sqrt 57
  ![(-40 * r / 57) * q 2 +
     (-25 * (2585 * k - 1092) / 344736) * q 4 +
     (-20 * (225 * k - 182) / 1197) * q 7 +
     (-(685 * k + 2184) / 2184) * p 0 +
     (-35 / 36) * p 1 +
     (325 / 4104) * p 4 +
     (520 / 171) * p 7,
    (-10 * r / 19) * q 5 +
     (-114 / 65) * p 0 +
     (-685 * k / 2184) * p 1 +
     (-5 / 8) * p 4 +
     (-8) * p 7,
    (-25 * r / 5472) * q 4 +
     (-5 * r / 114) * q 6 +
     (-5 * r / 57) * q 7 +
     (-10 * r / 57) * q 8 +
     (-685 * k / 2184) * p 2 +
     (-5 / 12) * p 5,
    (5 * r / 114) * q 5 +
     (-10 * r / 57) * q 9 +
     (-685 * k / 2184) * p 3 +
     (-5 / 12) * p 6,
    (-192 * r / 65) * q 2 +
     ((685 * k - 1092) / 1638) * q 4 +
     (32 * (275 * k + 546) / 1365) * q 7 +
     (-76 / 13) * p 1 +
     (-(685 * k - 728) / 2184) * p 4 +
     (64 / 5) * p 7,
    (-r / 26) * q 1 +
     (24 * r / 65) * q 3 +
     ((685 * k - 1092) / 1092) * q 5 +
     (-228 / 65) * p 2 +
     (-685 * k / 2184) * p 5,
    (-24 * r / 65) * q 2 +
     ((685 * k - 1092) / 1092) * q 6 +
     (-228 / 65) * p 3 +
     (-685 * k / 2184) * p 6,
    (r / 13) * q 2 +
     (-5 * (160 * k - 91) / 26208) * q 4 +
     ((685 * k - 1092) / 3276) * q 7 +
     (19 / 312) * p 1 +
     (5 / 288) * p 4 +
     (-(685 * k - 1456) / 2184) * p 7,
    (-r / 13) * q 2 +
     ((685 * k - 1092) / 1092) * q 8 +
     (-685 * k / 2184) * p 8,
    (-r / 13) * q 3 +
     ((685 * k - 1092) / 1092) * q 9 +
     (-685 * k / 2184) * p 9]

def M₁ (k : ℝ) : Jet →ₗ[ℝ] Jet where
  toFun z := (z.2 - (685 * k / 2184) • z.1, lower k z.1 z.2)
  map_add' a b := by
    refine Prod.ext ?_ ?_
    · change (a.2 + b.2) - (685 * k / 2184) • (a.1 + b.1) =
        (a.2 - (685 * k / 2184) • a.1) + (b.2 - (685 * k / 2184) • b.1)
      module
    · change lower k (a.1 + b.1) (a.2 + b.2) = lower k a.1 a.2 + lower k b.1 b.2
      ext i
      fin_cases i <;> simp [lower] <;> ring
  map_smul' c a := by
    refine Prod.ext ?_ ?_
    · change c • a.2 - (685 * k / 2184) • (c • a.1) =
        c • (a.2 - (685 * k / 2184) • a.1)
      module
    · change lower k (c • a.1) (c • a.2) = c • lower k a.1 a.2
      ext i
      fin_cases i <;> simp [lower] <;> ring

theorem M₁_eq (k : ℝ) (z : Jet) :
    M₁ k z = (z.2 - (685 * k / 2184) • z.1, lower k z.1 z.2) := rfl

theorem resonance (k : ℝ) (v : Five) : P (M₁ k (seed v)) = 0 := by
  have h : coeff (M₁ k (seed v)) = 0 := by
    ext i
    fin_cases i <;> simp [coeff, M₁_eq, seed, spatial, lower] <;> ring
  rw [projection, h]
  ext i <;> fin_cases i <;> simp [seed, spatial]

theorem P_M_P (k : ℝ) (z : Jet) : P (M₁ k (P z)) = 0 := by
  rw [projection z, resonance]

theorem no_time (z : Jet) :
    (P z).1 0 = 0 ∧ (P z).1 1 = 0 ∧ (P z).1 2 = 0 ∧ (P z).1 3 = 0 := by
  rw [projection]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem no_trace (z : Jet) :
    (5 / 24 : ℝ) * (P z).1 4 + 8 * (P z).1 7 = 0 := by
  rw [projection]
  simp [seed, spatial]
  ring

private theorem U_time (z : Jet) :
    (U z).1 0 = z.1 0 + z.2 0 - 325 / 4104 * (z.1 4 + z.2 4) -
      520 / 171 * (z.1 7 + z.2 7) := by
  simp [U_eq, leading, A]
  ring

theorem W_M_seed (k : ℝ) (v : Five) : (W k (M₁ k (seed v))).1 0 = 0 := by
  change k⁻¹ * (U (M₁ k (seed v))).1 0 = 0
  rw [U_time]
  apply mul_eq_zero_of_right
  simp [M₁_eq, seed, spatial, lower]
  ring

theorem W_M_P (k : ℝ) (z : Jet) : (W k (M₁ k (P z))).1 0 = 0 := by
  rw [projection, W_M_seed]

/-- Every solution of the first two formal equations has the coefficients
needed to cancel the simple and double poles of the ingoing coframe. -/
theorem cancellation {k : ℝ} (hk : k ≠ 0) {z u : Jet}
    (h0 : K k z = 0) (h1 : K k u = M₁ k z) :
    z.1 0 = 0 ∧ z.1 1 = 0 ∧ z.1 2 = 0 ∧ z.1 3 = 0 ∧ u.1 0 = 0 := by
  have hp := W_K hk z
  rw [h0, map_zero] at hp
  have hz : z = P z := sub_eq_zero.mp hp.symm
  have hu : W k (M₁ k (P z)) = u - P u := by rw [← hz, ← h1, W_K hk]
  have e := W_M_P k z
  rw [hu, Prod.fst_sub, Pi.sub_apply, (no_time u).1, sub_zero] at e
  rw [hz]
  obtain ⟨a,b,c,d⟩ := no_time z
  exact ⟨a,b,c,d,e⟩

#print axioms P_M_P
#print axioms no_trace
#print axioms W_M_P
#print axioms cancellation

end PC3461.Evans.Horizon
