import Turns.ReversalWalkJacobian
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# From vanishing partial derivatives to an actual ternary cube

In each nonzero monomial every exponent is a multiple of three. The
root is obtained by dividing the exponent vector by three, leaving
its coefficient unchanged.
-/
noncomputable section
namespace Turns.Reversal
open MvPolynomial

variable {σ : Type*}

/-- Vanishing derivatives force divisibility one exponent at a time. -/
theorem dvd_exponent {f : MvPolynomial σ (ZMod 3)} (h : ∀ i, pderiv i f = 0)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) (i : σ) : 3 ∣ m i := by
  by_cases h0 : m i = 0
  · rw [h0]
    exact dvd_zero 3
  have hc := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
  rw [h i, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.sub_add_single_one_cancel h0, Finsupp.tsub_apply,
    Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
    at hc
  exact (CharP.cast_eq_zero_iff (ZMod 3) 3 _).mp
    ((mul_eq_zero.mp hc.symm).resolve_left (mem_support_iff.mp hm))

def third (m : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.mapRange (fun n => n / 3) (by rfl) m

theorem ternary_cube {f : MvPolynomial σ (ZMod 3)} (h : ∀ i, pderiv i f = 0) :
    f = (∑ m ∈ f.support, monomial (third m) (f.coeff m)) ^ 3 := by
  rw [← frobenius_def, map_sum]
  refine (as_sum f).trans (Finset.sum_congr rfl ?_)
  intro m hm
  have hs : 3 • third m = m := by
    ext i
    rw [Finsupp.smul_apply, smul_eq_mul, third, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (dvd_exponent h hm i)
  have hc : ∀ a : ZMod 3, a ^ 3 = a := by decide
  rw [frobenius_def, monomial_pow, hs, hc]

theorem exists_cube (f : MvPolynomial σ ℤ)
    (h : ∀ i, (3 : MvPolynomial σ ℤ) ∣ pderiv i f) :
    ∃ g : MvPolynomial σ (ZMod 3), MvPolynomial.map (Int.castRingHom (ZMod 3)) f = g ^ 3 := by
  have hv (i : σ) : pderiv i (MvPolynomial.map (Int.castRingHom (ZMod 3)) f) = 0 := by
    rw [pderiv_map]
    exact (dvd_iff_map (ZMod 3) _).mp (h i)
  exact ⟨_, ternary_cube hv⟩

end Turns.Reversal
