import Turns.WalkTrace
import Turns.Matches
import Turns.LogDet
import Turns.Pressure

/-! An equality of power series, with the actual cubic pressure as target. -/
noncomputable section
namespace Turns.Walk
open Matrix PowerSeries

/-- Take the constant Laurent coefficient separately at each order in t. -/
def ctLogDet (T : Blocks ℂ) : PowerSeries ℂ :=
  mk fun n => (coeff n (logOf (LogDet.detSeries (symbol T)))).coeff 0

def IsingIdentity (μ : ℂ) (T : Blocks ℂ) : Prop :=
  μ • ctLogDet T = PowerSeries.map (algebraMap ℚ ℂ) Pressure.series

lemma ct_zero (T : Blocks ℂ) : coeff 0 (ctLogDet T) = 0 := by
  rw [ctLogDet, coeff_mk, coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (LogDet.constantCoeff_detSeries _)]
  rfl

theorem ct_mul (T : Blocks ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * coeff (n+1) (ctLogDet T) = - moment T (n+1) := by
  rw [ctLogDet, coeff_mk]
  have h := LogDet.coeff_logDet_mul (symbol T) n
  have e : (n : Laurent ℂ) + 1 = AddMonoidAlgebra.single 0 ((n : ℂ) + 1) := by
    change _ = algebraMap ℂ (Laurent ℂ) ((n : ℂ) + 1)
    rw [map_add, map_natCast, map_one]
  rw [e, mul_comm] at h
  have h' := congrArg (fun f : Laurent ℂ => f.coeff 0) h
  simpa only [AddMonoidAlgebra.coeff_single_mul_apply, moment, neg_zero, zero_add, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] using h'

theorem identity_iff (μ : ℂ) (T : Blocks ℂ) :
    IsingIdentity μ T ↔ Matches Pressure.coeff μ T := by
  have e (n : ℕ) :
      (coeff (n+1) (μ • ctLogDet T) = coeff (n+1)
        (PowerSeries.map (algebraMap ℚ ℂ) Pressure.series)) ↔
      (-μ * moment T (n+1) = algebraMap ℚ ℂ (((n:ℚ)+1) * Pressure.coeff (n+1))) := by
    rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map, Pressure.coeff]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    rw [← mul_right_inj' hn, mul_left_comm, ct_mul, mul_neg, ← neg_mul,
      map_mul, map_add, map_natCast, map_one]
  constructor
  · intro h n
    exact (e n).mp (congrArg (coeff (n+1)) h)
  · intro h
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_smul, ct_zero, smul_zero, PowerSeries.coeff_map]
      change 0 = algebraMap ℚ ℂ (Pressure.coeff 0)
      rw [Pressure.coeff_zero, map_zero]
    | succ n => exact (e n).mpr (h n)
end Turns.Walk
