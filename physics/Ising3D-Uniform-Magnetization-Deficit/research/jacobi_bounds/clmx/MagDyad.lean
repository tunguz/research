import PerDouble

/-!
# Field comparisons on dyadic covers of the cubic torus

Three successive binary lifts double the periods of a cube. For the
unnormalized partition gap we propagate its sign and minimum at zero
through every lift. For pressure differences the lift estimates add
after taking logarithms.
-/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem bondZ_pos (f : V → Fin 3 → V) (h : ℝ) : 0 < bondZ f h :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem bondZ_min (f : V → Fin 3 → V) (h : ℝ) : bondZ f 0 ≤ bondZ f h := by
  have symm : bondZ f (-h) = bondZ f h := by
    have hf : Function.Involutive (fun (σ : V → Bool) x => !(σ x)) := by
      intro σ
      funext x
      simp
    have hs (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]
    unfold bondZ
    refine Fintype.sum_bijective _ hf.bijective _ _ fun σ => ?_
    simp only [hs, mul_neg, neg_mul, neg_neg]
  suffices H : bondZ f 0 + bondZ f 0 ≤ bondZ f h + bondZ f (-h) by
    rw [symm] at H
    linarith only [H]
  have aux (x y : ℝ) : Real.exp x + Real.exp x ≤
      Real.exp (x + y) + Real.exp (x + -y) := by
    rw [← mul_two, Real.exp_add, Real.exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [Real.add_one_le_exp y, Real.add_one_le_exp (-y)]) (Real.exp_pos x).le
  unfold bondZ
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  simp only [zero_mul, Finset.sum_const_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
  exact aux _ _

private def Gap (u v : ℝ → ℝ) (h : ℝ) : Prop :=
  v 0 ≤ u 0 ∧ u 0 - v 0 ≤ u h - v h

private theorem gap_lift (f : V → Fin 3 → V) (w : V → Fin 3 → Bool)
    {h : ℝ} {u : ℝ → ℝ} (g : Gap u (bondZ f) h)
    (d : bondZ f 0 ^ 2 - bondZ (liftShift f w) 0 ≤
      bondZ f h ^ 2 - bondZ (liftShift f w) h) :
    Gap (fun t => u t ^ 2) (bondZ (liftShift f w)) h := by
  have hp := (bondZ_pos f 0).le
  have hv := bondZ_min f h
  have hu : u 0 ≤ u h := by linarith only [g.2, hv]
  refine ⟨(lift_le f w 0).trans (pow_le_pow_left₀ hp g.1 2), ?_⟩
  have H : u 0 ^ 2 - bondZ f 0 ^ 2 ≤ u h ^ 2 - bondZ f h ^ 2 := by
    rw [sq_sub_sq, sq_sub_sq]
    exact mul_le_mul (add_le_add hu hv) g.2 (sub_nonneg.mpr g.1)
      (add_nonneg (hp.trans (g.1.trans hu)) (hp.trans hv))
  linarith only [H, d]

private theorem Z_eight (n : ℕ) [NeZero n] : Z (2*n) = bondZ (eightShift n) := by
  funext t
  rw [Z_eq_bondZ, bondZ_congr _ _ _ (reassemble_step n)]

/-- If the gap of each binary lift is smallest at zero, so is the gap
between independent copies and a cube with dyadically larger sides. -/
theorem dyadic_gap
    (hd : ∀ {V : Type} [Fintype V] [DecidableEq V] (f : V → Fin 3 → V)
      (w : V → Fin 3 → Bool) (h : ℝ), bondZ f 0 ^ 2 - bondZ (liftShift f w) 0 ≤
        bondZ f h ^ 2 - bondZ (liftShift f w) h)
    (n : ℕ) [NeZero n] (j : ℕ) (h : ℝ) :
    Z n 0 ^ ((2^j)^3) - Z (2^j*n) 0 ≤ Z n h ^ ((2^j)^3) - Z (2^j*n) h := by
  suffices H : Gap (fun t => Z n t ^ ((2^j)^3)) (Z (2^j*n)) h from H.2
  induction j with
  | zero => simp [Gap]
  | succ j ih =>
    let m := 2^j*n
    rw [show Z m = bondZ (forward m) from funext (Z_eq_bondZ m)] at ih
    have A := gap_lift _ (seamA m) ih (hd _ _ h)
    have B := gap_lift _ (seamB m) A (hd _ _ h)
    have C := gap_lift _ (seamC m) B (hd _ _ h)
    have vol : (2^(j+1))^3 = (2^j)^3 * 2 * 2 * (2 : ℕ) := by
      rw [pow_succ (2 : ℕ) j, mul_pow]
      ring
    have side : Z (2^(j+1)*n) = Z (2*m) := by
      congr 1
      rw [pow_succ', mul_assoc]
    rw [vol, side, Z_eight]
    simpa only [← pow_mul, eightShift] using C

private theorem lift_log (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) {a b : ℝ}
    (h : bondZ (liftShift f w) a * (bondZ f b)^2 ≤
      bondZ (liftShift f w) b * (bondZ f a)^2) :
    2 * (Real.log (bondZ f b) - Real.log (bondZ f a)) ≤
      Real.log (bondZ (liftShift f w) b) - Real.log (bondZ (liftShift f w) a) := by
  have L := Real.log_le_log (mul_pos (bondZ_pos _ _) (pow_pos (bondZ_pos _ _) _)) h
  rw [Real.log_mul (bondZ_pos _ _).ne' (pow_ne_zero _ (bondZ_pos _ _).ne'),
    Real.log_mul (bondZ_pos _ _).ne' (pow_ne_zero _ (bondZ_pos _ _).ne'),
    Real.log_pow, Real.log_pow] at L
  norm_num at L
  linarith only [L]

/-- The pressure cost of doubling all three periods is nonincreasing in
the nonnegative field, given the cross-product comparison for one lift. -/
theorem dyadic_mono
    (hm : ∀ {V : Type} [Fintype V] [DecidableEq V] (f : V → Fin 3 → V)
      (w : V → Fin 3 → Bool) {a b : ℝ}, 0 ≤ a → a ≤ b →
        bondZ (liftShift f w) a * (bondZ f b)^2 ≤
          bondZ (liftShift f w) b * (bondZ f a)^2)
    (n : ℕ) [NeZero n] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pressure b n - pressure b (2*n) ≤ pressure a n - pressure a (2*n) := by
  have L : 8 * (lp n b - lp n a) ≤ lp (2*n) b - lp (2*n) a := by
    let f := forward n
    let g := liftShift f (seamA n)
    let k := liftShift g (seamB n)
    have A := lift_log f (seamA n) (hm _ _ ha hab)
    have B := lift_log g (seamB n) (hm _ _ ha hab)
    have C := lift_log k (seamC n) (hm _ _ ha hab)
    unfold lp
    rw [Z_eight, Z_eq_bondZ, Z_eq_bondZ]
    change 8 * (Real.log (bondZ f b) - Real.log (bondZ f a)) ≤
      Real.log (bondZ (liftShift k (seamC n)) b) - Real.log (bondZ (liftShift k (seamC n)) a)
    linarith only [A, B, C]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  simp only [pressure, NeZero.ne, ↓reduceDIte, pres, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  linarith only [L]

end Ising3D.Per
