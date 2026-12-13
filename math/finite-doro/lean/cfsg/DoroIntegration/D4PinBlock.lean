import DoroIntegration.D4Index
import CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.Block

/-!
# The eight signed simple root maps in the minuscule vector block

The AxiomMath block numbers the arms in order 0, 1, 3. In the hyperbolic
basis below they correspond to a, b, c. We account for this cyclic
difference from `pinIndex` by one pinned diagram rotation.
-/

noncomputable section
namespace Doro.Imported.PinBlock

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.Minuscule
  CFSG.TauCetiBridge.Twisted CFSG.HardMathSupport.Lang.Coordinator.D4Bridge

variable (F : Type) [Field F]

/-- Signed hyperbolic basis matching the block action, including the
parameter signs on both roots of each opposite pair. -/
def coords : Doro.D4.Vector F ≃ V F where
  toFun v := Sum.elim ![v 3,-v 6,v 5,v 4] ![-v 7,v 2,-v 1,-v 0]
  invFun w := ![-w (.inr 3),-w (.inr 2),w (.inr 1),w (.inl 0),
    w (.inl 3),w (.inl 2),-w (.inl 1),-w (.inr 0)]
  left_inv v := by
    funext i
    fin_cases i <;> simp
  right_inv w := by
    funext i
    cases i with
    | inl i => fin_cases i <;> simp
    | inr i => fin_cases i <;> simp

def vec : d4tData_valid.minGroup F →* Equiv.Perm (Doro.D4.Vector F) where
  toFun g := (coords F).trans ((blockRep F g).toEquiv.trans (coords F).symm)
  map_one' := by rw [map_one]; exact Equiv.ext fun x => (coords F).symm_apply_apply x
  map_mul' g h := by
    rw [map_mul]
    apply Equiv.ext
    intro x
    change (coords F).symm (blockRep F g (blockRep F h (coords F x))) =
      (coords F).symm (blockRep F g (coords F ((coords F).symm (blockRep F h (coords F x)))))
    rw [Equiv.apply_symm_apply]

def code (n : Node) (o : Bool) : Fin 24 :=
  let i := pinIndex n.rotate
  if o then ![4,6,8,10] i else ![0,1,2,3] i

theorem code_pos (n : Node) :
    Tag.D4.rootCertificate.root (code n false) = Pi.single (pinIndex n.rotate) 1 := by
  funext i; change Fin 4 at i
  cases n <;> fin_cases i <;> decide +kernel

theorem code_neg (n : Node) :
    Tag.D4.rootCertificate.root (code n true) = -Pi.single (pinIndex n.rotate) 1 := by
  funext i; change Fin 4 at i
  cases n <;> fin_cases i <;> decide +kernel

def generator (n : Node) (o : Bool) (t : F) : d4tData_valid.minGroup F :=
  d4tData_valid.xm F (Tag.D4.rootCertificate.root (code n o)) t

private theorem block_action (k : Fin 24) (t : F) (v : V F) :
    blockRep F (d4tData_valid.xm F (Tag.D4.rootCertificate.root k) t) v =
      v + t • ((rS k : F) • nMap (rU k) (rW k) v) := by
  rw [blockRep_apply]
  change psi F ((d4tData_valid.xu F (Tag.D4.rootCertificate.root k) t :
    Module.End F (M F)) (phi F v)) = _
  rw [MinData.Valid.xu_apply, rootOp_root_d4, E_phi, map_add, map_smul, psi_phi, psi_phi]

set_option maxHeartbeats 1800000 in
theorem vec_generator (n : Node) (o : Bool) (t : F) :
    vec F (generator F n o t) = (pinRoot n o t).val := by
  apply Equiv.ext
  intro v
  apply (coords F).injective
  change coords F ((coords F).symm (blockRep F (generator F n o t) (coords F v))) =
    coords F (step (pinPair n o).1 (pinPair n o).2 t v)
  rw [Equiv.apply_symm_apply, generator, block_action, nMap_apply]
  funext i
  cases i with
  | inl i =>
    cases n <;> cases o <;> fin_cases i <;>
      simp [code, pinIndex, Node.rotate, rS, rU, rW, rootData, dualC, coords,
        step, mate, pinPair, Fin.reduceFinMk] <;> ring
  | inr i =>
    cases n <;> cases o <;> fin_cases i <;>
      simp [code, pinIndex, Node.rotate, rS, rU, rW, rootData, dualC, coords,
        step, mate, pinPair, Fin.reduceFinMk] <;> ring

end Doro.Imported.PinBlock
