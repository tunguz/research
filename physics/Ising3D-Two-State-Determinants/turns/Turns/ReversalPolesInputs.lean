import Turns.ReversalPolesRows
import Turns.ReversalWalkInvariant
import Turns.ReversalWalkFourth
import Turns.Orders
import Turns.RationalScale
import Turns.Frontier

/-! # Scaling the pressure identities and eliminating the reversal determinant -/

noncomputable section
namespace Turns.Reversal.Poles
open Walk MvPolynomial

abbrev ZPoly := MvPolynomial (Fin 8) ℤ

def insert : Fin 9 → ZPoly :=
  ![X 0,X 1,2 * X 2,X 3,X 4,2 * X 2 ^ 2,X 5,X 6,X 7]

def reduced (n : ℕ) : ZPoly :=
  eval₂Hom C insert (T n)

structure Decoded (U : ZPoly) (R : ℕ → Poly) : Prop where
  divided : 3 * U = reduced 18 - reduced 6 ^ 3
  roots : ∀ n, active n → row R n ^ Residue.rootExponent n =
    MvPolynomial.map (Int.castRingHom (ZMod 3)) (if n = 18 then U else reduced n)

variable {K : Type*} [Field K]

def ruleOf (A B D : Mat K) := rule A D fun _ _ => B

def compressed (A B D : Mat K) : Pt K :=
  ![A.trace,B.trace,D.trace/2,A.det,B.det,(A*B).trace,(A*D).trace,(B*D).trace]

theorem compressed_scale (s : K) (A B D : Mat K) (j : Fin 8) :
    compressed (s • A) (s • B) (s • D) j = s ^ weight j * compressed A B D j := by
  fin_cases j <;> simp [compressed, Matrix.trace_smul, weight,
    smul_eq_mul] <;> ring

theorem scaled_rule (s : K) (A B D : Mat K) :
    mapBlocks (s * ·) (ruleOf A B D) = ruleOf (s • A) (s • B) (s • D) := by
  rw [ruleOf, map_rule]
  rfl

variable [CharZero K]

theorem det_reversal {D : Mat K} (h : (D ^ 2).trace = 0) :
    2 * (D.trace / 2) ^ 2 = D.det := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pow_two] at h
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  linear_combination h / 2

theorem eval_reduced (A B D : Mat K)
    (hD : (D ^ 2).trace = 0) (n : ℕ) :
    eval₂Hom (Int.castRingHom K) (compressed A B D) (reduced n) =
      eval₂Hom (Int.castRingHom K) (coords A B D) (T n) := by
  rw [reduced,map_eval₂Hom]
  apply eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
  funext i
  fin_cases i <;> simp [insert,coords,compressed,det_reversal hD]
  ring

theorem evaluate_moment (A B D : Mat K)
    (hD : (D ^ 2).trace = 0) (n : ℕ) :
    moment (ruleOf A B D) n =
      6 * eval₂Hom (Int.castRingHom K) (compressed A B D) (reduced n) := by
  rw [ruleOf,moment_eq,eval_reduced _ _ _ hD]
  rfl

/-- A hypothetical solution over a number field also gives one over any
algebraically closed field of characteristic zero, with multiplier unchanged. -/
theorem embed_solution [IsAlgClosed K] {q : ℚ} (h : UniformOver q) :
    ∃ A B D : Mat K, Matches Pressure.coeff (algebraMap ℚ K q) (ruleOf A B D) := by
  obtain ⟨L,_,A,D,B,hm⟩ := h
  let φ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] K).comp L.val
  have hφ := hm.map φ
  rw [map_rule, φ.commutes] at hφ
  exact ⟨A.map φ, B.map φ, D.map φ, hφ⟩

/-- All scaled trace identities at once. -/
def Rows (Q : ℚ) (s : K) (A B D : Mat K) : Prop :=
  ∀ n : ℕ, 0 < n → moment (ruleOf A B D) n = 6 * (Q : K) * Pressure.z n * s ^ n

theorem scaled_solution {q : ℚ} (hq : q ≠ 0) {A B D : Mat K}
    (hm : Matches Pressure.coeff (algebraMap ℚ K q) (ruleOf A B D)) (s : K) :
    Rows (-2 / q) s (s • A) (s • B) (s • D) := by
  intro n hn
  have hf : -algebraMap ℚ K q * moment (ruleOf A B D) n = (Pressure.V n : K) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hm j, ← map_intCast (algebraMap ℚ K), Pressure.V_cast, Nat.cast_succ]
  rw [Pressure.V, Int.cast_mul, Int.cast_ofNat] at hf
  change -(q : K) * _ = _ at hf
  rw [← scaled_rule,Rational.moment_scale, Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]
  have hnq : (q : K) ≠ 0 := by exact_mod_cast hq
  field_simp
  linear_combination -(s ^ n) * hf

variable {Q : ℚ} {s : K} {A B D : Mat K}

theorem Rows.reversal (h : Rows Q s A B D) : (D ^ 2).trace = 0 := by
  have hz : Pressure.z 2 = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Pressure.z_cast, Pressure.coeff_two]
    norm_num
  have he := h 2 (by decide)
  rw [hz, Int.cast_zero, mul_zero, zero_mul, ruleOf, moment_two] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem Rows.equation (h : Rows Q s A B D) (n : ℕ) (hn : 0 < n) :
    eval₂Hom (Int.castRingHom K) (compressed A B D) (reduced n) =
      (Q : K) * Pressure.z n * s ^ n := by
  have he := h n hn
  rw [evaluate_moment _ _ _ h.reversal, mul_assoc (6 : K), mul_assoc (6 : K)] at he
  exact mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0) he

omit [CharZero K] in
theorem Rows.rescale (h : Rows Q s A B D) (x : K) :
    Rows Q (x * s) (x • A) (x • B) (x • D) := by
  intro n hn
  rw [← scaled_rule,Rational.moment_scale,h n hn,mul_pow]
  ring

end Turns.Reversal.Poles
