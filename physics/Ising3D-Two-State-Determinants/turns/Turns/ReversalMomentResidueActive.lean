import Turns.ReversalMomentTwist
import Turns.ReversalMomentAxisLaurentEdge

/-! # Representatives for the one- and two-axis parts of the pole -/
noncomputable section
namespace Turns.ReversalMoment.Cone
open AddMonoidAlgebra (single)

variable {K : Type*} [CommRing K]

def oneActive (i : Ix) : Prop := i.2.2.1 < 0 ∧ 0 ≤ i.2.2.2.1 ∧ 0 ≤ i.2.2.2.2
def twoActive (i : Ix) : Prop := i.2.2.1 < 0 ∧ i.2.2.2.1 < 0 ∧ 0 ≤ i.2.2.2.2

instance (i : Ix) : Decidable (oneActive i) := by unfold oneActive; infer_instance
instance (i : Ix) : Decidable (twoActive i) := by unfold twoActive; infer_instance

/-- The three cyclic copies have already canceled the factor 1/3.
The minus sign accounts for extracting the negative logarithm. -/
def representative (p : Ix → Prop) [DecidablePred p] (k d : ℕ) : Ph K →+ K where
  toFun f := f.coeff.sum fun i a =>
    if i.1.toNat = d ∧ p i then -(project (single i a)).coeff (-(k:ℤ)) else 0
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add,Finsupp.sum_add_index' (by simp)]
    intro i a b
    split <;> simp [AddMonoidAlgebra.single_add, add_comm]

theorem representative_single (p : Ix → Prop) [DecidablePred p] (k d : ℕ) (i : Ix) (a : K) :
    representative p k d (single i a) =
      if i.1.toNat = d ∧ p i then -(project (single i a)).coeff (-(k:ℤ)) else 0 := by
  change (single i a).coeff.sum (fun j b =>
    if j.1.toNat = d ∧ p j then -(project (single j b)).coeff (-(k:ℤ)) else 0) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

end Turns.ReversalMoment.Cone
