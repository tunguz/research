import Turns.ReversalMomentCone
import Turns.ReversalWalkTensorSymbol

/-!
# Bond substitution in the Laurent coefficient ring at the last pole

The marked parameter weight specializes to one. Both τ and all three
axis denominators specialize to units of the walk power series ring.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Walk ReversalTensor

abbrev Bond (K : Type*) [CommRing K] := (Laurent K)⟦X⟧

variable {K : Type*} [CommRing K]

def bondD (i : Fin 3) : Bond K := 1+X^2-(weight true i + weight false i)

@[simp] theorem bondD_zero (i : Fin 3) : constantCoeff (bondD (K:=K) i) = 1 := by
  simp [bondD, weight0]

theorem bondD_split (i : Fin 3) :
    bondD (K:=K) i = (1-weight true i)*(1-weight false i) := by
  rw [bondD, ← weight_mul i]
  ring

def τunit (K : Type*) [CommRing K] : (Bond K)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff (1-X^2 : Bond K)))).unit

def dunit (K : Type*) [CommRing K] (i : Fin 3) : (Bond K)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff (bondD (K:=K) i)))).unit

@[simp] theorem τunit_val : (↑(τunit K) : Bond K) = 1-X^2 := rfl
@[simp] theorem dunit_val (i : Fin 3) : (↑(dunit K i) : Bond K) = bondD i := rfl

def bondMonomial (K : Type*) [CommRing K] : Multiplicative Ix →* (Bond K)ˣ :=
  MonoidHom.mk' (fun m => let i := m.toAdd
    τunit K ^ i.2.1 * dunit K 0 ^ i.2.2.1 * dunit K 1 ^ i.2.2.2.1 * dunit K 2 ^ i.2.2.2.2)
    (by
      intro i j
      change τunit K ^ (i.toAdd.2.1+j.toAdd.2.1) * dunit K 0 ^ (i.toAdd.2.2.1+j.toAdd.2.2.1) *
          dunit K 1 ^ (i.toAdd.2.2.2.1+j.toAdd.2.2.2.1) *
          dunit K 2 ^ (i.toAdd.2.2.2.2+j.toAdd.2.2.2.2) = _
      simp only [zpow_add]
      ac_rfl)

def bonds (K : Type*) [CommRing K] : Ph K →+* Bond K :=
  AddMonoidAlgebra.liftNCRingHom ReversalTensor.scalar (Units.coeHom _ |>.comp (bondMonomial K))
    (fun _ _ => Commute.all _ _)

theorem bonds_single (i : Ix) (a : K) :
    bonds K (AddMonoidAlgebra.single i a) = ReversalTensor.scalar a *
      ((τunit K ^ i.2.1).val * (dunit K 0 ^ i.2.2.1).val * (dunit K 1 ^ i.2.2.2.1).val *
       (dunit K 2 ^ i.2.2.2.2).val) := by
  rw [bonds,AddMonoidAlgebra.liftNCRingHom_single]
  rfl

end Turns.ReversalMoment.Cone
