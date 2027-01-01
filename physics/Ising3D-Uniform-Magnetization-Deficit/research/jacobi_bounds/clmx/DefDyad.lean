import DefDefs
import MagDyad
import MagLift
import DefBase

/-! Propagation of the susceptibility deficit through dyadic covers. -/

noncomputable section
namespace Ising3D.Per

open private bondZ_min Z_eight from MagDyad

-- A common upper bound on the squared partition ratios lets the estimates
-- for successive covers add with the same coefficient.
private def Deficit (u v : ℝ → ℝ) (k h : ℝ) : Prop :=
  0 ≤ var0 v - k * var0 u ∧
  ∀ K : ℝ, (v h / v 0)^2 ≤ K →
    h * (var0 v - k * var0 u) ≤ K * (tot v h - k * tot u h)

private theorem deficit_lift (hL : LiftBound) {V : Type} [Fintype V] [DecidableEq V]
    (f : V → Fin 3 → V) (w : V → Fin 3 → Bool)
    {h k : ℝ} (hh : 0 < h) {u : ℝ → ℝ} (d : Deficit u (bondZ f) k h) :
    Deficit u (bondZ (liftShift f w)) (k * 2) h := by
  let b := bondZ f
  let g := bondZ (liftShift f w)
  have hb : 0 < b h / b 0 := div_pos (bond_pos _ _) (bond_pos _ _)
  have hg : 1 ≤ g h / g 0 := (one_le_div₀ (bond_pos _ _)).mpr (bondZ_min _ _)
  have hr : (b h / b 0)^2 ≤ g h / g 0 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (bond_pos _ _) _) (bond_pos _ _), mul_comm]
    exact lift_ratio f w le_rfl hh.le
  obtain ⟨hv, ht⟩ := hL f w h hh
  have hm : 0 ≤ tot g h - 2 * tot b h :=
    nonneg_of_mul_nonneg_right ((mul_nonneg hh.le hv).trans ht)
      (mul_pos (pow_pos hb _) (zero_lt_one.trans_le hg))
  constructor
  · linear_combination hv + 2 * d.1
  intro K hK
  -- The one-lift coefficient lies between the old and new squared ratios.
  have hc : (b h / b 0)^2 * (g h / g 0) ≤ K := by
    apply le_trans _ hK
    rw [sq (g h / g 0)]
    exact mul_le_mul_of_nonneg_right hr (zero_le_one.trans hg)
  have prev := d.2 K ((le_mul_of_one_le_right (sq_nonneg _) hg).trans hc)
  have next := ht.trans (mul_le_mul_of_nonneg_right hc hm)
  linear_combination next + 2 * prev

private theorem deficit_cubes (hL : LiftBound) (n : ℕ) [NeZero n] (j : ℕ)
    (h : ℝ) (hh : 0 < h) : Deficit (Z n) (Z (2^j*n)) (((2 : ℝ)^j)^3) h := by
  induction j with
  | zero =>
    have side : Z (2^0*n) = Z n := by congr 1; simp
    rw [side]
    simp [Deficit]
  | succ j ih =>
    let m := 2^j*n
    rw [show Z m = bondZ (forward m) from funext (Z_eq_bondZ m)] at ih
    have A := deficit_lift hL _ (seamA m) hh ih
    have B := deficit_lift hL _ (seamB m) hh A
    have C := deficit_lift hL _ (seamC m) hh B
    have vol : (2^(j+1))^3 = (2^j)^3 * 2 * 2 * (2 : ℝ) := by
      rw [pow_succ (2 : ℝ) j, mul_pow]
      ring
    have side : Z (2^(j+1)*n) = Z (2*m) := by
      congr 1
      rw [pow_succ', mul_assoc]
    rw [vol, side, Z_eight]
    exact C

/-- The field response on a dyadic cover controls its excess susceptibility. -/
theorem dyadic_deficit (hL : LiftBound) (n : ℕ) [NeZero n] (j : ℕ) (h : ℝ) (hh : 0 < h) :
    0 ≤ chi (2^j*n) - chi n ∧
    h * (chi (2^j*n) - chi n) ≤
      (Z (2^j*n) h / Z (2^j*n) 0)^2 * (periodicMean h (2^j*n) - periodicMean h n) := by
  obtain ⟨hv, ht⟩ := deficit_cubes hL n j h hh
  specialize ht _ le_rfl
  have vol : ((2^j*n : ℕ) : ℝ)^3 = ((2 : ℝ)^j)^3 * (n : ℝ)^3 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  have hp : 0 < ((2^j*n : ℕ) : ℝ)^3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  rw [var0_Z, var0_Z, ← mul_assoc, ← vol, ← mul_sub] at hv ht
  rw [tot_Z, tot_Z, ← mul_assoc (((2 : ℝ)^j)^3), ← vol, ← mul_sub,
    mul_left_comm h, mul_left_comm ((_ / _) ^ 2)] at ht
  exact ⟨nonneg_of_mul_nonneg_right hv hp, (mul_le_mul_iff_right₀ hp).mp ht⟩

end Ising3D.Per
