import Turns.Walk
import Turns.EulerProduct
import Turns.LogDet
import Mathlib.Tactic.LinearCombination

/-!
# The divided trace row from the integral Euler product

For a matrix over a ring with a Frobenius lift at three, the traces of
powers 18 and 6 are congruent modulo nine after applying the lift to
the latter. On Laurent polynomials multiply all exponents by three in
addition to lifting the coefficients. The constant term then recovers
the scalar congruence. This requires no inversion of three.
-/

noncomputable section
namespace Turns.CycleRow
open Walk

variable {R : Type*} [CommRing R]

private theorem ghostSix (x : ℕ → R) :
    Euler.poleGhost x 6 = x 1 ^ 6 + 2 * x 2 ^ 3 + 3 * x 3 ^ 2 + 6 * x 6 := by
  have h : Nat.divisors 6 = {1, 2, 3, 6} := by decide +kernel
  rw [Euler.poleGhost, h]
  norm_num
  ring

private theorem ghostEighteen (x : ℕ → R) :
    Euler.poleGhost x 18 = x 1 ^ 18 + 2 * x 2 ^ 9 + 3 * x 3 ^ 6 +
      6 * x 6 ^ 3 + 9 * x 9 ^ 2 + 18 * x 18 := by
  have h : Nat.divisors 18 = {1, 2, 3, 6, 9, 18} := by decide +kernel
  rw [Euler.poleGhost, h]
  norm_num
  ring

private theorem cube_difference {a b : R} (h : 3 ∣ a - b) :
    9 ∣ a ^ 3 - b ^ 3 := by
  obtain ⟨k, hk⟩ := h
  rw [sub_eq_iff_eq_add.mp hk]
  exact ⟨3*k^3 + 3*k^2*b + k*b^2, by ring⟩

theorem ghost_congruence (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a) (x : ℕ → R) :
    9 ∣ Euler.poleGhost x 18 - φ (Euler.poleGhost x 6) := by
  rw [ghostSix, ghostEighteen]
  obtain ⟨a,ha⟩ := cube_difference (hφ (x 1 ^ 2))
  obtain ⟨b,hb⟩ := cube_difference (hφ (x 2))
  obtain ⟨c,hc⟩ := hφ (x 3 ^ 2)
  obtain ⟨d,hd⟩ := hφ (x 6)
  refine ⟨a + 2*b + c + 2*d + x 9 ^ 2 + 2*x 18, ?_⟩
  simp only [map_add, map_mul, map_ofNat, map_pow] at *
  linear_combination ha + 2 * hb + 3 * hc + 6 * hd

/-- The trace congruence requires no nonsingularity of the matrix. -/
theorem matrix_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a) (M : Matrix ι ι R) :
    9 ∣ (M ^ 18).trace - φ ((M ^ 6).trace) := by
  let A := LogDet.detSeries M
  let V := PowerSeries.X * (PowerSeries.mk fun n => -(M ^ (n + 1)).trace)
  have hv : V * A = PowerSeries.X * PowerSeries.derivative A := by
    unfold A V
    rw [LogDet.derivative_detSeries, ← mul_assoc]
  have h (n : ℕ) : (M ^ (n + 1)).trace = Euler.poleGhost (Euler.parameters A) (n + 1) := by
    have hh := Euler.coeff_eq_neg_poleGhost (LogDet.constantCoeff_detSeries M) hv (n + 1)
    unfold V at hh
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, neg_inj] at hh
    exact hh
  rw [h 17, h 5]
  exact ghost_congruence φ hφ _

section Laurent
open AddMonoidAlgebra

def tripleSite : Site →+ Site where
  toFun d := 3 • d
  map_zero' := by simp
  map_add' := by simp [smul_add]

def triple (φ : R →+* R) : Laurent R →+* Laurent R :=
  (mapDomainRingHom R tripleSite).comp (mapRingHom Site φ)

@[simp] theorem triple_single (φ : R →+* R) (d : Site) (a : R) :
    triple φ (single d a) = single (3 • d) (φ a) := by
  rw [triple, RingHom.comp_apply, mapRingHom_single]
  exact mapDomain_single

theorem cube_lift_add {φ : R →+* R} {x y : R} (hx : 3 ∣ x ^ 3 - φ x)
    (hy : 3 ∣ y ^ 3 - φ y) : 3 ∣ (x + y) ^ 3 - φ (x + y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+b+x*y*(x+y), ?_⟩
  rw [map_add]
  linear_combination ha + hb

theorem triple_congruent (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a) (f : Laurent R) :
    3 ∣ f ^ 3 - triple φ f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => exact cube_lift_add hf hg
  | single d r =>
    rw [single_pow, triple_single, ← single_sub]
    obtain ⟨s,hs⟩ := hφ r
    rw [hs]
    refine ⟨single (3 • d) s, ?_⟩
    have h : (3 : Laurent R) = single 0 (3 : R) := by
      simpa using (AddMonoidAlgebra.natCast_def (R := R) (M := Site) 3)
    rw [h, single_mul_single, zero_add]

theorem triple_ct (φ : R →+* R) (f : Laurent R) :
    (triple φ f).coeff 0 = φ (f.coeff 0) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
  | single d r =>
    simp only [triple_single, coeff_single, Finsupp.single_apply,
      nsmul_eq_zero_iff_right (by decide : (3 : ℕ) ≠ 0)]
    split <;> simp

theorem ct_congruence (φ : R →+* R) (a b : Laurent R)
    (hd : 9 ∣ a - triple φ b) : 9 ∣ a.coeff 0 - φ (b.coeff 0) := by
  obtain ⟨s,hs⟩ := hd
  have h : (9 : Laurent R) = single 0 (9 : R) := by
    simpa using (AddMonoidAlgebra.natCast_def (R := R) (M := Site) 9)
  rw [h] at hs
  have he := congrArg (fun f : Laurent R => f.coeff 0) hs
  rw [coeff_sub, Finsupp.sub_apply, triple_ct, coeff_single_zero_mul] at he
  exact ⟨s.coeff 0, he⟩

/-- Specialize the matrix congruence to the constant Laurent coefficient.
The torsion-free site lattice makes this commute with the lift. -/
theorem moment_congruence (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a) (T : Blocks R) :
    9 ∣ moment T 18 - φ (moment T 6) := by
  exact ct_congruence φ _ _ (matrix_congruence (triple φ) (triple_congruent φ hφ) (symbol T))

end Laurent

/-- Assumptions only on the two specific moments, with no divisibility
condition on the remaining orders. -/
theorem six_divided (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a) (T : Blocks R)
    {a b : R} (ha : moment T 18 = 6 * a) (hb : moment T 6 = 6 * b) :
    9 ∣ 6 * (a - b ^ 3) := by
  obtain ⟨s,hs⟩ := moment_congruence φ hφ T
  obtain ⟨t,ht⟩ := hφ b
  rw [ha,hb,map_mul,map_ofNat] at hs
  refine ⟨s - 2 * t, ?_⟩
  linear_combination hs - 6 * ht

end Turns.CycleRow
