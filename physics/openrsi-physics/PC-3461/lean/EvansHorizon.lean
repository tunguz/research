import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The leading two matrices for the ingoing radial-gauge equation at s = 7/5.
The coordinates are the unscaled ten amplitudes and ten weighted derivatives
from research/exterior/kerr_evans, Section 3. The numbers here are inputs.
The reduction of the Einstein equations to these coefficients is external.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace PC3461.Evans.Horizon

abbrev Ten := Fin 10 → ℝ
abbrev Five := Fin 5 → ℝ
abbrev Jet := Ten × Ten

/-- Lower-left block of L, before projection to the trace-free part. -/
def A (q : Ten) : Ten :=
  ![-325 / 4104 * q 4 - 520 / 171 * q 7, 0, 0, 0,
    2 / 3 * q 4 - 64 / 5 * q 7, q 5, q 6, -5 / 288 * q 4 + q 7 / 3, q 8, q 9]

def L : Jet →ₗ[ℝ] Jet where
  toFun z := (z.2, A z.1)
  map_add' a b := by
    refine Prod.ext rfl ?_
    change A (a.1 + b.1) = A a.1 + A b.1
    ext i
    fin_cases i <;> simp [A] <;> ring
  map_smul' c a := by
    refine Prod.ext rfl ?_
    change A (c • a.1) = c • A a.1
    ext i
    fin_cases i <;> simp [A] <;> ring

theorem leading (z : Jet) : L z = (z.2, A z.1) := rfl

/-- The spatial trace-free part in the top block. -/
def spatial (v : Five) : Ten :=
  ![0,0,0,0,v 0,v 1,v 2,-5 / 192 * v 0,v 3,v 4]

def seed (v : Five) : Jet := (spatial v, spatial v)

def take (q : Ten) : Five := ![q 4, q 5, q 6, q 8, q 9]

def coeff (z : Jet) : Five :=
  ![(z.1 4 + z.2 4) / 3 - 32 / 5 * (z.1 7 + z.2 7),
    (z.1 5 + z.2 5) / 2, (z.1 6 + z.2 6) / 2,
    (z.1 8 + z.2 8) / 2, (z.1 9 + z.2 9) / 2]

def Z : Jet →ₗ[ℝ] Jet := L ^ 4
def P : Jet →ₗ[ℝ] Jet := (1 / 2 : ℝ) • (Z + Z * L)

theorem six_four : L ^ 6 = L ^ 4 := by
  apply LinearMap.ext
  intro z
  change (A (A (A z.1)), A (A (A z.2))) = (A (A z.1), A (A z.2))
  have aux (q : Ten) : A (A (A q)) = A (A q) := by
    ext i
    fin_cases i <;> simp [A] <;> ring
  rw [aux, aux]

theorem projection (z : Jet) : P z = seed (coeff z) := by
  change (1 / 2 : ℝ) • ((A (A z.1), A (A z.2)) + (A (A z.2), A (A (A z.1)))) = _
  ext i <;> fin_cases i <;> simp [A, seed, spatial, coeff] <;> ring

theorem seed_read (v : Five) : take (seed v).1 = v := by
  ext i
  fin_cases i <;> rfl

theorem seed_fixed (v : Five) : L (seed v) = seed v := by
  rw [leading]
  refine Prod.ext rfl ?_
  change A (spatial v) = spatial v
  ext i
  fin_cases i <;> simp [A, spatial] <;> ring

theorem kernel_iff (z : Jet) : L z = z ↔ ∃! v : Five, z = seed v := by
  constructor
  · intro h
    have p : P z = z := by
      change (1 / 2 : ℝ) • (L (L (L (L z))) + L (L (L (L (L z))))) = z
      simp only [h]
      module
    have eq := p.symm.trans (projection z)
    refine ⟨coeff z, eq, ?_⟩
    intro w hw
    have e := congrArg (fun s : Jet => take s.1) (hw.symm.trans eq)
    simpa only [seed_read] using e
  · rintro ⟨v, rfl, _⟩
    exact seed_fixed v

theorem P_seed (v : Five) : P (seed v) = seed v := by
  change (1 / 2 : ℝ) • (L (L (L (L (seed v)))) + L (L (L (L (L (seed v)))))) = _
  simp only [seed_fixed]
  module

theorem P_sq (z : Jet) : P (P z) = P z := by
  rw [projection z, P_seed]

theorem L_P (z : Jet) : L (P z) = P z := by rw [projection z, seed_fixed]

theorem P_L (z : Jet) : P (L z) = P z := by
  change (1 / 2 : ℝ) • (L (L (L (L (L z)))) + L (L (L (L (L (L z)))))) = _
  have h : L (L (L (L (L (L z))))) = L (L (L (L z))) :=
    congrArg (fun f : Jet →ₗ[ℝ] Jet => f z) six_four
  rw [h, add_comm]
  rfl

/-- Unscaled complementary inverse. Multiplication by 1/k is deferred. -/
def U : Jet →ₗ[ℝ] Jet :=
  (1 - Z) * (1 + L + L ^ 2 + L ^ 3) + (1 / 2 : ℝ) • (Z - P)

theorem L_six (z : Jet) : L (L (L (L (L (L z))))) = L (L (L (L z))) :=
  congrArg (fun f : Jet →ₗ[ℝ] Jet => f z) six_four

theorem U_eq (z : Jet) :
    U z = z + L z + L (L z) + L (L (L z)) -
      (7 / 4 : ℝ) • L (L (L (L z))) - (9 / 4 : ℝ) • L (L (L (L (L z)))) := by
  change
    (z + L z + L (L z) + L (L (L z))) -
      L (L (L (L (z + L z + L (L z) + L (L (L z)))))) +
      (1 / 2 : ℝ) • (L (L (L (L z))) -
        (1 / 2 : ℝ) • (L (L (L (L z))) + L (L (L (L (L z)))))) = _
  simp only [map_add, L_six]
  module

theorem U_L (z : Jet) : U (L z) = L (U z) := by
  rw [U_eq, U_eq]
  simp only [map_add, map_smul, map_sub]

theorem P_U (z : Jet) : P (U z) = 0 := by
  rw [U_eq]
  simp only [map_add, map_smul, map_sub, P_L]
  module

theorem invert (z : Jet) : U z - L (U z) = z - P z := by
  rw [U_eq]
  change _ = z - (1 / 2 : ℝ) • (L (L (L (L z))) + L (L (L (L (L z)))))
  simp only [map_add, map_smul, map_sub, L_six]
  module

def K (k : ℝ) : Jet →ₗ[ℝ] Jet := k • (1 - L)
def W (k : ℝ) : Jet →ₗ[ℝ] Jet := k⁻¹ • U

theorem K_W {k : ℝ} (hk : k ≠ 0) (z : Jet) : K k (W k z) = z - P z := by
  change k • (k⁻¹ • U z - L (k⁻¹ • U z)) = _
  rw [map_smul, ← smul_sub, smul_inv_smul₀ hk, invert]

theorem W_K {k : ℝ} (hk : k ≠ 0) (z : Jet) : W k (K k z) = z - P z := by
  change k⁻¹ • U (k • (z - L z)) = _
  rw [map_smul, inv_smul_smul₀ hk, map_sub, U_L, invert]

theorem K_P (k : ℝ) (z : Jet) : K k (P z) = 0 := by
  change k • (P z - L (P z)) = 0
  rw [L_P, sub_self, smul_zero]

theorem P_K (k : ℝ) (z : Jet) : P (K k z) = 0 := by
  change P (k • (z - L z)) = 0
  rw [map_smul, map_sub, P_L, sub_self, smul_zero]

theorem P_W (k : ℝ) (z : Jet) : P (W k z) = 0 := by
  change P (k⁻¹ • U z) = 0
  rw [map_smul, P_U, smul_zero]

/-- Five projection columns used at the inner endpoint. -/
def place (v : Five) : Jet := (![0,0,0,0,v 0,v 1,v 2,0,v 3,v 4], 0)

theorem pivot (v : Five) :
    take (P (place v)).1 = ![v 0 / 3,v 1 / 2,v 2 / 2,v 3 / 2,v 4 / 2] := by
  rw [projection, seed_read]
  ext i
  fin_cases i <;> simp [coeff, place]

theorem independent : Function.Injective (fun v => P (place v)) := by
  intro a b h
  have e := congrArg (fun z : Jet => take z.1) h
  change take (P (place a)).1 = take (P (place b)).1 at e
  rw [pivot, pivot] at e
  ext i
  have u := congrFun e i
  fin_cases i <;> simpa using u

#print axioms six_four
#print axioms kernel_iff
#print axioms P_sq
#print axioms K_W
#print axioms W_K
#print axioms pivot
#print axioms independent

end PC3461.Evans.Horizon
