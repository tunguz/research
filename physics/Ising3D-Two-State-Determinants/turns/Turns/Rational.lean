import Turns.Frobenius
import Turns.PressureEuler
import Turns.RationalExtend
import Turns.RationalScale
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Kronecker
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Rationality of the pressure multiplier over number fields

After clearing denominators, the length-four equation and its Frobenius
transform agree with the length-`4p` equation away from primes dividing
`12 D`. Thus every reduction of the scaled multiplier is fixed by Frobenius.
Every root of the reduced minimal polynomial occurs in this way. Weak
Chebotarev then gives degree one.
-/

namespace Turns.Rational

open NumberField Walk

variable {K : Type*} [Field K] [NumberField K]

/-- The Euler congruence gives equality of the two ghost components in
every field of characteristic `p`. -/
private theorem V_reduce (F : Type*) [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] :
    (Pressure.V (4 * p) : F) = (Pressure.V 4 : F) := by
  rw [Nat.mul_comm, ← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff F p]
  exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _))
    (Pressure.V_congruence hp.out 4 (by decide))

omit [NumberField K] in
/-- At a good prime, the length-four moment stays nonzero, so comparing
the two equations forces the multiplier into the prime field. -/
theorem fixed_reduction {D : ℤ} {θ : 𝓞 K} {Y : Blocks (𝓞 K)}
    (h : ∀ n : ℕ, 0 < n → -θ * moment Y n = (D : 𝓞 K) ^ (n + 1) * (Pressure.V n : 𝓞 K))
    {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (hd : ¬(p : ℤ) ∣ D * 12) (φ : 𝓞 K →+* F) : φ θ ^ p = φ θ := by
  have h' (n : ℕ) (hn : 0 < n) :
      -φ θ * moment (mapBlocks φ Y) n = (D : F) ^ (n + 1) * (Pressure.V n : F) := by
    simpa only [map_mul, map_neg, map_pow, map_intCast, map_moment] using congrArg φ (h n hn)
  have hD : (D : F) * (Pressure.V 4 : F) ≠ 0 := by
    rw [Pressure.V_four, ← Int.cast_mul, ne_eq, CharP.intCast_eq_zero_iff F p]
    exact hd
  have hu : moment (mapBlocks φ Y) 4 ≠ 0 := by
    apply right_ne_zero_of_mul (a := -φ θ)
    rw [h' 4 (by decide)]
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul hD)) (right_ne_zero_of_mul hD)
  have h₁ := congrArg (frobenius F p) (h' 4 (by decide))
  rw [map_mul, map_neg, map_mul, map_pow, map_intCast, map_intCast,
    frobenius_def, frobenius_def] at h₁
  have h₂ := h' (4 * p) (Nat.mul_pos (by decide) hp.out.pos)
  have hDp : (D : F) ^ p = (D : F) := map_intCast (frobenius F p) D
  rw [moment_mul_prime _ 4 p, V_reduce F p, pow_succ, Nat.mul_comm 4 p, pow_mul, hDp,
    ← pow_succ] at h₂
  exact neg_injective (mul_right_cancel₀ (pow_ne_zero p hu) (h₁.trans h₂.symm))

open Polynomial

/-- All roots of the reduced polynomial lie in the prime field. Multiplicities
are irrelevant, so there is no need to exclude discriminant primes. -/
theorem splits_of_fixed (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (h : ∀ φ : 𝓞 K →+* AlgebraicClosure (ZMod p), φ θ ^ p = φ θ) :
    ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).Splits := by
  let F := AlgebraicClosure (ZMod p)
  let i := algebraMap (ZMod p) F
  refine Splits.of_splits_map i (IsAlgClosed.splits _) ?_
  intro x hx
  have hx' := isRoot_of_mem_roots hx
  rw [map_map, RingHom.ext_int (i.comp (Int.castRingHom (ZMod p))) (algebraMap ℤ F),
    IsRoot.def, eval_map, ← aeval_def] at hx'
  obtain ⟨φ, rfl⟩ := exists_reduction θ x hx'
  have hbot := (Subfield.mem_bot_iff_pow_eq_self F p).mpr (h φ)
  exact (show (⊥ : Subfield F) ≤ i.fieldRange from bot_le) hbot

/-- Away from a fixed set of prime divisors, Frobenius invariance at
every reduction characterizes a rational integer. -/
theorem integer_of_fixed (θ : 𝓞 K) (N : ℤ) (hN : N ≠ 0)
    (h : ∀ (p : ℕ) [Fact p.Prime], ¬(p : ℤ) ∣ N →
      ∀ φ : 𝓞 K →+* AlgebraicClosure (ZMod p), φ θ ^ p = φ θ) :
    ∃ a : ℤ, (a : 𝓞 K) = θ := by
  have hi := RingOfIntegers.isIntegral θ
  have hirr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (minpoly.monic hi).isPrimitive).mp (minpoly.irreducible hi)
  have hd : (minpoly ℤ θ).natDegree ≤ 1 := by
    refine Ising3D.ack_natDegree_le_one_of_splits_off_thin _ hirr _
      (Ising3D.ack_summable_indicator_union_dvd ∅ N hN (by simp)) ?_
    intro p hp
    have : Fact (Nat.Prime p) := ⟨p.prop⟩
    exact splits_of_fixed θ p (h p fun hdvd => hp (Set.mem_union_right _ hdvd))
  exact minpoly.natDegree_eq_one_iff.mp (hd.antisymm (minpoly.natDegree_pos hi))

/-- No assumption on the pattern of turn blocks is needed. -/
theorem multiplier_numberField {l : K} {T : Blocks K} (h : Matches Pressure.coeff l T) :
    ∃ q : ℚ, algebraMap ℚ K q = l := by
  obtain ⟨D, θ, Y, hD, hθ, hY⟩ := integral_model h
  obtain ⟨a, ha⟩ := integer_of_fixed θ (D * 12) (mul_ne_zero hD (by decide))
    (fun p _ hp => fixed_reduction hY p hp)
  have hθ' : (a : K) = D * l := by
    rw [← map_intCast (algebraMap (𝓞 K) K), ha]
    exact hθ
  refine ⟨(a : ℚ) / D, ?_⟩
  rw [map_div₀, map_intCast, map_intCast, hθ', mul_comm, mul_div_cancel_right₀]
  exact_mod_cast hD

end Turns.Rational
