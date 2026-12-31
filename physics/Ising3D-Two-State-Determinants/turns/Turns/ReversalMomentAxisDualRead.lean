import Turns.ReversalMomentAxisPhase
import Turns.ReversalMomentAxisDualLog

/-!
# Reading a single active axis in first-order dual numbers

The square-zero component records one unit of slack in the supporting
inequality. The zero component has none and must be read one coefficient
later, on either the active or the inactive axes.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Reversal.Poles

variable {K : Type*} [Field K]

def singleRead (K : Type*) [Field K] (k : ℕ) : DualNumber (Inactive K) →+ K where
  toFun F := (Nat.centralBinom (k/2):K) * constantCoeff (F.snd.coeff 0) +
    (reflected K (k/2)).coeff 1 * constantCoeff (F.fst.coeff 0) +
    (Nat.centralBinom (k/2):K) * coeff 1 (F.fst.coeff 0)
  map_zero' := by simp
  map_add' a b := by simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]; ring

theorem singleRead_apply (k : ℕ) (F : DualNumber (Inactive K)) :
    singleRead K k F =
      (Nat.centralBinom (k/2):K) * constantCoeff (F.snd.coeff 0) +
      (reflected K (k/2)).coeff 1 * constantCoeff (F.fst.coeff 0) +
      (Nat.centralBinom (k/2):K) * coeff 1 (F.fst.coeff 0) := rfl

def thirdB (p e b : K) : Inactive K := inactiveC K (2*p+8*e-2*b^2)

def thirdC (p e g b : K) (v : K⟦X⟧) : Inactive K :=
  -inactiveC K b * (rootA p e v + inactiveC K (2*p+8*e+4*g))

end Turns.ReversalMoment.Cone
