import Turns.SpinComputeJac
import Turns.SpinComputeFit

/-!
# A general spinor solution through 13 with a mismatch at 14

The four equations at orders 6, 8, 10 and 12 have a simple common
zero modulo 37 at (a, m, n², d²) = (27, 11, 30, 16). Lifting preserves
the nonzero fourth moment and the discrepancy at order 14. The complex
specialization preserves both nonvanishing conditions as well.
-/

noncomputable section
namespace Turns.SpinCompute

open MvPolynomial

namespace Smooth

abbrev P := MvPolynomial (Fin 4) ℤ

def eqn (k : ℕ) : P := integral (row k) - (Residue.pressure k : P) * integral (row 4)

def system (i : Fin 4) : P := eqn (2*i.val + 6)

def good : P := integral (row 4) * eqn 14

def z : Fin 4 → ZMod 37 := ![27,11,30,16]

theorem integral_complex (p : Fin 4 → ℂ) (ts : Sparse.Poly)
    {k : ℕ} (h : ts.all (wellFormed k) = true) :
    aeval p (integral ts) = aeval (point p) (Sparse.ev ts) := by
  induction ts with
  | nil => simp [integral, Sparse.ev]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ht := h.1
    simp only [wellFormed, Bool.and_eq_true, beq_iff_eq] at ht
    rw [integral, map_add, Sparse.ev, map_add, ih h.2]
    simp only [integralTerm, Sparse.evTerm, map_mul, map_pow, map_intCast, aeval_X,
      point, ht.2, one_pow, pow_zero, mul_one]

theorem eqn_complex (p : Fin 4 → ℂ) {k : ℕ} (hk : check k) :
    aeval p (eqn k) = fitEq p k := by
  simp only [eqn, map_sub, map_mul, map_intCast, integral_complex p _ hk.2,
    integral_complex p _ check4.2, fitEq, valP]

theorem zero_mod : ∀ i, aeval z (system i) = 0 := by
  intro i
  simp only [system, eqn, map_sub, map_mul, map_intCast, integral_aeval]
  fin_cases i <;> decide +kernel

theorem nonzero_mod : aeval z good ≠ 0 := by
  simp only [good, eqn, map_mul, map_sub, map_intCast, integral_aeval]
  decide +kernel

def jac : Matrix (Fin 4) (Fin 4) (ZMod 37) :=
  !![15,36,34,18; 35,15,10,34; 27,7,21,35; 0,33,29,26]

theorem jacobian : (Matrix.of fun i j => aeval z (pderiv j (system i))) = jac := by
  ext i j
  simp only [Matrix.of_apply, system, eqn, map_sub, pderiv_mul, Derivation.map_intCast,
    zero_mul, zero_add, map_mul, map_intCast, partial_aeval]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem jacobian_det : aeval z (Lift.minor system id) = 30 := by
  rw [Lift.aeval_minor]
  change (Matrix.of fun i j => aeval z (pderiv j (system i))).det = 30
  rw [jacobian, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  decide +kernel

theorem root : ∃ p : Fin 4 → ℂ,
    (∀ i : Fin 4, fitEq p (2*i.val+6) = 0) ∧ valP p 4 ≠ 0 ∧ fitEq p 14 ≠ 0 := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hdet : aeval z (Lift.minor system id) ≠ 0 := by rw [jacobian_det]; decide
  obtain ⟨y,hy,_,he,_⟩ := Lift.exists_lift system id z zero_mod hdet
  obtain ⟨p,hp,hg⟩ := Specialization.exists_complex_of_int_nonzero system good y he
    (Lift.isUnit_aeval hy nonzero_mod).ne_zero
  rw [good, map_mul, integral_complex p _ check4.2, eqn_complex p check14] at hg
  refine ⟨p, ?_, mul_ne_zero_iff.mp hg⟩
  intro i
  have hi : check (2*i.val+6) := by
    fin_cases i
    · exact check6
    · exact check8
    · exact check10
    · exact check12
  rw [← eqn_complex p hi]
  exact hp i

end Smooth

theorem exists_fit13 : ∃ a m n d μ : ℂ,
    Walk.Through 13 μ (Spin.reduced a m n d) ∧ ¬ Walk.Through 14 μ (Spin.reduced a m n d) := by
  obtain ⟨p,h,h₄,h₁₄⟩ := Smooth.root
  exact fit_exists p h h₄ h₁₄

end Turns.SpinCompute
