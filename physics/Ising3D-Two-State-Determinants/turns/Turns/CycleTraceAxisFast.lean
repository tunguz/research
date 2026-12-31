import Turns.CycleTraceAxisEval
import Turns.PrecisionSplit

/-! The marked factor is the actual Euler derivative with respect to t. -/
noncomputable section
namespace Turns.Leading.TraceWord.Phase

open PowerSeries CycleSeries

variable (R : Type*) [CommRing R] (j : Fin 3)

def deltaUnit : (S R)ˣ :=
  (show IsUnit (delta R j) by rw [isUnit_iff_constantCoeff]; simp [delta, phase]).unit

theorem delta_mul_fast : delta R j * (1 + runs (1:R) j) = 1 - X^2 := by
  have h (s : Walk.Ray) : (1 - phase R s) * rayRun (1:R) s = phase R s := by
    rw [rayRun, map_one, mul_one, mul_left_comm, mul_invOfUnit _ 1 (by simp [phase]), mul_one]
  rw [delta, runs, ← phase_prod R j, mul_add, mul_one, mul_add, mul_right_comm _ _
    (rayRun 1 (j,true)), h, mul_assoc _ _ (rayRun 1 (j,false)), h]
  ring

theorem delta_euler : X * d⁄dX (delta R j) = delta R j - (1-X^2) := by
  have hu (s : Walk.Ray) : X * d⁄dX (phase R s) = phase R s := by
    simp [phase, Derivation.leibniz]
  rw [delta, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub,
    map_sub, derivative_one, ← phase_prod R j]
  linear_combination
    (phase R (j,false) - 1) * hu (j,true) + (phase R (j,true) - 1) * hu (j,false)

theorem marked_fast :
    delta R j * (X * d⁄dX (1 + runs (1:R) j)) =
    -2 + (1-X^2) + (1-X^2)*(1 + runs (1:R) j) := by
  have hh := congrArg (fun f : S R => X * d⁄dX f) (delta_mul_fast R j)
  beta_reduce at hh
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub,
    derivative_one, sq, Derivation.leibniz, smul_eq_mul, derivative_X,
    mul_add, mul_left_comm X (delta R j), mul_left_comm X (1 + runs (1:R) j),
    delta_euler] at hh
  linear_combination hh - delta_mul_fast R j

/-- A phase binomial with integral exponent, covering both signs. -/
def axisPair (k : ℤ) : S R :=
  let w := (Decay.tauUnit R ^ k).val
  CycleBoth.phase (j,true) w * CycleBoth.phase (j,false) w

theorem axisPair_eq (k : ℤ) :
    axisPair R j k = (deltaUnit R j ^ k).val := by
  let f (b : Bool) := Units.map ((CycleBoth.phaseRingHom (R := R) (j,b)).toMonoidHom)
  have e : deltaUnit R j = f true (Decay.tauUnit R) * f false (Decay.tauUnit R) := by
    apply Units.ext
    change delta R j =
      CycleBoth.phaseRingHom (j,true) (1-X) * CycleBoth.phaseRingHom (j,false) (1-X)
    rw [map_sub, map_sub, map_one, map_one, CycleBoth.phaseRingHom_apply,
      CycleBoth.phaseRingHom_apply, CycleBoth.phase_X, CycleBoth.phase_X]
    rfl
  rw [e, mul_zpow, ← map_zpow, ← map_zpow]
  rfl

def raw (s n m : ℕ) : S R :=
  (1-X^2)^s * axisPair R j ((m:ℤ) - n)

theorem raw_eq (s n m : ℕ) :
    raw R j s n m =
      (1-X^2)^s * ((deltaUnit R j)⁻¹).val^n * (delta R j)^m := by
  rw [raw, axisPair_eq, sub_eq_add_neg (m:ℤ), zpow_add, zpow_neg, zpow_natCast, zpow_natCast,
    ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    mul_comm ((deltaUnit R j).val^m), ← mul_assoc]
  rfl

theorem fast_eq : 1 + runs (1:R) j = (1 - X^2) * ((deltaUnit R j)⁻¹).val := by
  apply (deltaUnit R j).isUnit.mul_left_cancel
  rw [mul_left_comm _ (1-X^2), Units.mul_inv, mul_one]
  exact delta_mul_fast R j

theorem marked_fast_eq :
    X * d⁄dX (1 + runs (1:R) j) =
      (-2 + (1-X^2) + (1-X^2)*(1 + runs (1:R) j)) * ((deltaUnit R j)⁻¹).val := by
  apply (deltaUnit R j).isUnit.mul_left_cancel
  rw [mul_left_comm _ (-2 + _ + _), Units.mul_inv, mul_one]
  exact marked_fast R j

def fastProduct (n : ℕ) (dagger : Bool) : S R :=
  CycleTraceRoot.power (1 + runs (1:R) j) (X * d⁄dX (1 + runs (1:R) j)) n dagger

theorem fastProduct_false (n m : ℕ) :
    fastProduct R j n false * delta R j ^ m = raw R j n n m := by
  simp only [fastProduct, CycleTraceRoot.power, Bool.false_eq_true, ↓reduceIte]
  rw [raw_eq, fast_eq, mul_pow]

theorem fastProduct_true (n m : ℕ) (hn : 0 < n) :
    fastProduct R j n true * delta R j ^ m =
      -2 * raw R j (n-1) n m + raw R j n n m + raw R j (n+1) (n+1) m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [fastProduct, CycleTraceRoot.power, ↓reduceIte, Nat.succ_sub_one, raw_eq]
  rw [marked_fast_eq, fast_eq, mul_pow]
  simp only [pow_succ _ n, pow_succ _ n.succ]
  ring

end Turns.Leading.TraceWord.Phase
