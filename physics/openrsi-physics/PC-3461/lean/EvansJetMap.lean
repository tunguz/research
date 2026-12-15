import EvansGridSystem
import EvansLaunch

/-! Identify the vector variables of the equation with the two blocks
of the singular initial-value problem, including its sparse row action. -/
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Pack

def flatten : Horizon.Jet →ₗ[ℝ] Vec := LinearMap.pi Arb.slot
def unflatten (v : Vec) : Horizon.Jet :=
  (fun i => v (Fin.castAdd 10 i), fun i => v (Fin.natAdd 10 i))

theorem flat_left (q : Horizon.Jet) (i : Fin 10) :
    flatten q (Fin.castAdd 10 i) = q.1 i := by
  change Arb.slot _ q = _
  rw [Arb.slot, Fin.append_left]
  rfl

theorem flat_right (q : Horizon.Jet) (i : Fin 10) :
    flatten q (Fin.natAdd 10 i) = q.2 i := by
  change Arb.slot _ q = _
  rw [Arb.slot, Fin.append_right]
  rfl

theorem flatter (q : Horizon.Jet) : unflatten (flatten q) = q :=
  Prod.ext (funext (flat_left q)) (funext (flat_right q))

theorem unflatter (v : Vec) : flatten (unflatten v) = v := by
  funext i
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i => exact flat_left _ _
  | right i => exact flat_right _ _

theorem flatten_norm (q : Horizon.Jet) : ‖flatten q‖ = ‖q‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => Arb.slot_bound j q
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · rw [← flat_left]; exact norm_le_pi_norm _ _
  · rw [← flat_right]; exact norm_le_pi_norm _ _

theorem flatten_vec (x : Horizon.Jet) : flatten x =
    ![x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.1 9,
      x.2 0,x.2 1,x.2 2,x.2 3,x.2 4,x.2 5,x.2 6,x.2 7,x.2 8,x.2 9] := by
  funext i
  fin_cases i <;> rfl

theorem row_sum (s : Rate) (r : Arb.Row) (q : Horizon.Jet) :
    ∑ j, evaluate s (selectRow j r) * flatten q j = Arb.eval s r q := by
  induction r with
  | nil => simp [selectRow, evaluate, Arb.eval]
  | cons a z ih =>
    have he (j) : evaluate s (selectRow j (a::z)) =
        (if a.column = j then (a.num:ℝ) * Arb.mono s a.kind else 0) +
        evaluate s (selectRow j z) := by
      rw [selectRow]
      split <;> simp [evaluate]
    simp only [he, add_mul, sum_add_distrib, ih, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true, Arb.eval, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl

theorem row_block (s : Rate) (r : Fin 20 → Arb.Row) (d : ℕ) (q : Horizon.Jet)
    (i : Fin 20) : flatten (Arb.block s r d q) i = (d:ℝ)⁻¹ * Arb.eval s (r i) q := by
  induction i using Fin.addCases (m := 10) (n := 10) with
  | left i => rw [flat_left]; rfl
  | right i => rw [flat_right]; rfl

theorem correction_sum (b : Side) (s : Rate) (l : Fin 17) (q : Horizon.Jet) (i : Fin 20) :
    ∑ j, (correction b i j l).eval s * flatten q j =
      (freqDen b:ℝ)^(l.val+1) * flatten (Arb.C b s l q) i := by
  have hC : Arb.C b s l = Arb.block s (sparse b l) (divisor b l) := by cases b <;> rfl
  rw [hC, row_block, ← row_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [correction, Form.scale_eval]
  simp only [Form.eval, Int.cast_pow, Int.cast_natCast, Nat.cast_pow, div_eq_inv_mul, mul_assoc]

#print axioms flatten_norm
#print axioms row_sum
#print axioms correction_sum
end PC3461.Evans.Pack
