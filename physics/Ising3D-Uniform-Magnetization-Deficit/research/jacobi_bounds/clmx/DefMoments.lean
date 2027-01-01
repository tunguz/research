import DefDefs

/-! Nonnegative mixed moments of the four-spin coordinates. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

private theorem axis_nonneg (n : ℕ) : 0 ≤ (2 : ℝ)^n + (-2)^n := by
  apply neg_le_iff_add_nonneg.mp
  simpa only [abs_pow, abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
    neg_le_abs ((-2 : ℝ)^n)

private theorem sign_nonneg (m n : ℕ) : 0 ≤ 1 + (-1 : ℝ)^m * (-1)^n := by
  apply neg_le_iff_add_nonneg.mp
  simpa using neg_le_abs ((-1 : ℝ)^m * (-1)^n)

-- The sixteen states give the eight signed axes and the eight sign vectors
-- with product one. In the latter sum the last sign is fixed by the first three.
private theorem coord_sum (a b c d : ℕ) :
    (∑ q : Quad, coord 0 q ^ a * coord 1 q ^ b * coord 2 q ^ c * coord 3 q ^ d) =
    (2^a + (-2)^a) * 0^b * 0^c * 0^d +
    0^a * (2^b + (-2)^b) * 0^c * 0^d +
    0^a * 0^b * (2^c + (-2)^c) * 0^d +
    0^a * 0^b * 0^c * (2^d + (-2)^d) +
    (1 + (-1)^a * (-1)^d) * (1 + (-1)^b * (-1)^d) * (1 + (-1)^c * (-1)^d) := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, coord, sgn]
  rcases neg_one_pow_eq_or ℝ d with hd | hd <;> rw [hd] <;> ring

private theorem coord_nonneg (n : Fin 4 → ℕ) :
    0 ≤ ∑ q : Quad, ∏ i, coord i q ^ n i := by
  simp only [Fin.prod_univ_four, coord_sum]
  have ha := axis_nonneg (n 0)
  have hb := axis_nonneg (n 1)
  have hc := axis_nonneg (n 2)
  have hd := axis_nonneg (n 3)
  have h₁ := sign_nonneg (n 0) (n 3)
  have h₂ := sign_nonneg (n 1) (n 3)
  have h₃ := sign_nonneg (n 2) (n 3)
  positivity

private theorem prod_by_count {I : Type} [Fintype I] [DecidableEq I]
    (l : List I) (f : I → ℝ) :
    (l.map f).prod = ∏ i, f i ^ l.count i := by
  rw [Finset.prod_list_map_count]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

theorem quad_moments {V : Type} [Fintype V] [DecidableEq V] (l : List (V × Fin 4)) :
    0 ≤ ∑ σ : V → Quad, (l.map (fun i => gen i σ)).prod := by
  simp only [prod_by_count, Fintype.prod_prod_type, gen]
  rw [← Fintype.prod_sum (κ := fun _ : V => Quad)
    (fun x q => ∏ i, coord i q ^ l.count (x, i))]
  exact Finset.prod_nonneg fun x _ => coord_nonneg (fun i => l.count (x, i))

end Ising3D.Per
