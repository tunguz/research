import Magnetization.FourierFiniteDefs

/-! # The finite-torus Green identity

Each character diagonalizes the positive Laplacian. Its eigenvalue vanishes
precisely for the trivial character, so the Laplacian of the inverse kernel
is a point source with the uniform component removed.
-/

noncomputable section
namespace Magnetization.Fourier

open Ising3D Finset
open scoped ComplexConjugate

variable {L : ℕ} [NeZero L]

private theorem char_neg (a : ZMod L) :
    ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

private theorem char_re_le_one (a : ZMod L) :
    (ZMod.stdAddChar a).re ≤ 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)

private theorem char_re_lt_one {a : ZMod L} (ha : a ≠ 0) :
    (ZMod.stdAddChar a).re < 1 := by
  refine (char_re_le_one a).lt_of_ne fun h => ha (ZMod.injective_stdAddChar ?_)
  rw [AddChar.map_zero_eq_one]
  refine Complex.ext h ?_
  change (ZMod.stdAddChar a).im = 0
  apply Complex.abs_re_eq_norm.mp
  rw [h, abs_one, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem eigen_zero : eigen (0 : InfraSite L) = 0 := by
  simp [eigen]

theorem eigen_pos {k : InfraSite L} (hk : k ≠ 0) : 0 < eigen k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  exact sum_pos' (fun j _ => sub_nonneg.mpr (char_re_le_one _))
    ⟨i, mem_univ i, sub_pos.mpr (char_re_lt_one hi)⟩

theorem eigen_neg (k : InfraSite L) : eigen (-k) = eigen k := by
  simp only [eigen, Pi.neg_apply, char_neg, Complex.conj_re]

theorem mode_comm (k x : InfraSite L) : mode k x = mode x k := by
  simp only [mode, mul_comm]

theorem mode_neg (k x : InfraSite L) : mode k (-x) = conj (mode k x) := by
  simp only [mode, Pi.neg_apply, mul_neg, sum_neg_distrib, char_neg]

theorem mode_zero (k : InfraSite L) : mode k 0 = 1 := by
  simp [mode]

theorem mode_add (k x y : InfraSite L) : mode k (x + y) = mode k x * mode k y := by
  simp only [mode, Pi.add_apply, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]

theorem mode_unit (k : InfraSite L) (i : Fin 3) :
    mode k (infraUnit L i) = ZMod.stdAddChar (k i) := by
  unfold mode
  rw [sum_eq_single i]
  · rw [infraUnit_apply_self, mul_one]
  · intro j _ h
    rw [infraUnit_apply_ne L h, mul_zero]
  · simp

/-- Character orthogonality on the frequency or position torus. -/
theorem sum_mode (k : InfraSite L) :
    (∑ x, mode k x) = if k = 0 then (Fintype.card (InfraSite L) : ℂ) else 0 := by
  split_ifs with hk
  · subst k
    simp [mode]
  let χ : AddChar (InfraSite L) ℂ := ⟨mode k, mode_zero k, mode_add k⟩
  apply AddChar.sum_eq_zero_of_ne_one (ψ := χ)
  intro h
  apply hk
  funext i
  apply ZMod.injective_stdAddChar
  rw [← mode_unit, Pi.zero_apply, AddChar.map_zero_eq_one]
  change χ (infraUnit L i) = 1
  rw [h, one_apply]

/-- Taking real parts of the two opposite shifts gives the cosine factor. -/
theorem lap_mode (k x : InfraSite L) :
    lap (fun y => (mode k y).re) x = eigen k * (mode k x).re := by
  unfold lap eigen
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [sub_eq_add_neg x, mode_add, mode_neg, mode_unit]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [NeZero L] in
theorem lap_div (f : InfraSite L → ℝ) (a : ℝ) (x : InfraSite L) :
    lap (fun y => f y / a) x = lap f x / a := by
  simp only [lap, ← mul_div_assoc, ← sub_div, ← sum_div]

omit [NeZero L] in
theorem lap_sum {α : Type*} (s : Finset α) (f : α → InfraSite L → ℝ) (x : InfraSite L) :
    lap (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, lap (f k) x := by
  simp only [lap, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]

private theorem lap_mode_div (k x : InfraSite L) :
    lap (fun y => (mode k y).re / eigen k) x =
      (mode k x).re - if k = 0 then 1 else 0 := by
  rw [lap_div (fun y => (mode k y).re), lap_mode]
  by_cases h : k = 0
  · subst k
    simp [eigen_zero, mode_comm (0 : InfraSite L), mode_zero]
  · rw [ite_eq_right h, sub_zero, mul_div_cancel_left₀ _ (eigen_pos h).ne']

/-- The constant character is absent from the Green kernel. -/
theorem sum_green (L : ℕ) [NeZero L] : (∑ x : InfraSite L, green x) = 0 := by
  unfold green
  rw [← sum_div, sum_comm]
  suffices (∑ k : InfraSite L, ∑ x, (mode k x).re / eigen k) = 0 by rw [this, zero_div]
  refine sum_eq_zero fun k _ => ?_
  rw [← sum_div, ← Complex.re_sum, sum_mode]
  split_ifs with hk
  · rw [hk, eigen_zero, div_zero]
  · rw [Complex.zero_re, zero_div]

/-- Point source identity with the spatial average subtracted. -/
theorem lap_green (x : InfraSite L) :
    lap green x = (if x = 0 then 1 else 0) - 1 / (Fintype.card (InfraSite L) : ℝ) := by
  unfold green
  rw [lap_div (fun y => ∑ k, (mode k y).re / eigen k),
    lap_sum univ (fun k y => (mode k y).re / eigen k)]
  simp only [lap_mode_div, sum_sub_distrib, mode_comm _ x, ← Complex.re_sum, sum_mode]
  rw [Fintype.sum_ite_eq' 0 (fun _ : InfraSite L => (1 : ℝ)), sub_div]
  by_cases hx : x = 0
  · rw [ite_eq_left hx, ite_eq_left hx, Complex.natCast_re, div_self (by positivity)]
  · rw [ite_eq_right hx, ite_eq_right hx, Complex.zero_re, zero_div]

end Magnetization.Fourier
