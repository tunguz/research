import DoroPilot.D4Action
import DoroPilot.CanonicalTriality

/-!
# The graph automorphisms on the pinned D₄ vector representation

For each positive or negative simple root, the three displayed elementary matrices
form a related triple. All polynomial identities here are on the split Zorn algebra
before passage to norm-one elements or scalar signs.
-/

namespace Doro.D4

open Zorn
variable {F : Type*} [Field F]

private def leftNode : Node → Node
  | .central => .central | .a => .b | .b => .a | .c => .c

private def rightNode : Node → Node
  | .central => .central | .a => .c | .b => .b | .c => .a

private def op (n : Node) (o : Bool) (t : F) (x : Zorn.Matrix F) : Zorn.Matrix F :=
  matrixOf ((pinRoot n o t).val (coords x))

local macro "expand_pin" : tactic =>
  `(tactic| (ext <;>
    dsimp [op, pinRoot, pinPair, root, stepPerm, step, mate, coords, matrixOf,
      leftNode, rightNode, Node.rotate, Node.swap, bar, Zorn.mul, Zorn.scale, Zorn.cross, Zorn.dot]
      <;> ring))

theorem pinned_related (n : Node) (o : Bool) (t : F) (x y : Zorn.Matrix F) :
    Zorn.mul (op (leftNode n) o t x) (op (rightNode n) o t y) = op n o t (Zorn.mul x y) := by
  cases n <;> cases o <;> expand_pin

private theorem bar_pin (n : Node) (o : Bool) (t : F) (x : Zorn.Matrix F) :
    bar (op n o t (bar x)) = op n.swap o t x := by
  cases n <;> cases o <;> expand_pin

private def pinPerm (n : Node) (o : Bool) (t : F) := restrictPaige F (pinRoot n o t)

def pinTriple (n : Node) (o : Bool) (t : F) : Autotopism (Paige F) :=
  ⟨(pinPerm (leftNode n) o t, pinPerm (rightNode n) o t, pinPerm n o t), by
    intro x y
    obtain ⟨x,rfl⟩ := project_surjective x
    obtain ⟨y,rfl⟩ := project_surjective y
    apply congrArg project
    exact Subtype.ext (pinned_related n o t x.val y.val)⟩

theorem third_pinTriple (n : Node) (o : Bool) (t : F) :
    thirdProj _ (pinTriple n o t) = restrictPaige F (pinRoot n o t) := rfl

private theorem pin_conj (n : Node) (o : Bool) (t : F) :
    rc (pinPerm n o t) jperm = pinPerm n.swap o t := by
  ext a
  obtain ⟨x,rfl⟩ := project_surjective a
  change loopInv (restrictPaige F (pinRoot n o t) (loopInv (project x))) =
    restrictPaige F (pinRoot n.swap o t) (project x)
  rw [loopInv_project, restrict_project, loopInv_project, restrict_project]
  exact congrArg project (Subtype.ext (bar_pin n o t x.val))

theorem third_pinTriple_rotate (n : Node) (o : Bool) (t : F) :
    thirdProj _ (autoRho _ (pinTriple n o t)) = restrictPaige F (pinRoot n.rotate o t) := by
  change rc (pinPerm (rightNode n) o t) jperm = _
  rw [pin_conj]; cases n <;> rfl

theorem third_pinTriple_swap (n : Node) (o : Bool) (t : F) :
    thirdProj _ (autoSigma _ (pinTriple n o t)) = restrictPaige F (pinRoot n.swap o t) :=
  pin_conj n o t

end Doro.D4
