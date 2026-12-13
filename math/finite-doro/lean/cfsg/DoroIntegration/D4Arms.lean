import DoroIntegration.D4Index
import CFSG.HardMathSupport.Lang.D4Three.NormalForm

/-! # The complete diagram group of the pinned split D₄ model

The three arms in the projective model are numbered 3, 0, 1 in Cartan
coordinates. The correspondence below allows every permutation of them.
-/

noncomputable section

namespace Doro.Imported.Split

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.HardMathSupport.Lang.D4Three

local notation "S₃" => Equiv.Perm (Fin 3)
local notation "G" => adjointGroup Tag.D4
local notation "X" => adjX Tag.D4
local notation "Y" => adjY Tag.D4

variable {F : Type} [Field F]


def moveNode (p : S₃) : Node → Node
  | .central => .central
  | .a => outerNode (p 0)
  | .b => outerNode (p 1)
  | .c => outerNode (p 2)

theorem move_outer (p : S₃) (i : Fin 3) :
    moveNode p (outerNode i) = outerNode (p i) := by fin_cases i <;> rfl

theorem move_mul (p q : S₃) (n : Node) :
    moveNode (p*q) n = moveNode p (moveNode q n) := by
  cases n with
  | central => rfl
  | a => exact (move_outer p (q 0)).symm
  | b => exact (move_outer p (q 1)).symm
  | c => exact (move_outer p (q 2)).symm

theorem move_one (n : Node) : moveNode 1 n = n := by cases n <;> rfl

def nodeAction (p : S₃) : Equiv.Perm Node where
  toFun := moveNode p
  invFun := moveNode p⁻¹
  left_inv n := by rw [← move_mul, inv_mul_cancel, move_one]
  right_inv n := by rw [← move_mul, mul_inv_cancel, move_one]

def arms : S₃ →* Equiv.Perm (Fin 4) where
  toFun p := pinIndex.permCongr (nodeAction p)
  map_one' := by
    apply Equiv.Perm.ext
    intro i
    change pinIndex (moveNode 1 (pinIndex.symm i)) = i
    rw [move_one, Equiv.apply_symm_apply]
  map_mul' p q := by
    apply Equiv.Perm.ext
    intro i
    change pinIndex (moveNode (p*q) (pinIndex.symm i)) =
      pinIndex (moveNode p (pinIndex.symm (pinIndex (moveNode q (pinIndex.symm i)))))
    rw [move_mul, Equiv.symm_apply_apply]

theorem arms_apply (p : S₃) (n : Node) :
    arms p (pinIndex n) = pinIndex (moveNode p n) := by
  change pinIndex (moveNode p (pinIndex.symm (pinIndex n))) = _
  rw [Equiv.symm_apply_apply]

theorem arms_rho : arms s3PermFrame.ρ = d4Rho := by
  apply Equiv.Perm.ext
  intro i
  fin_cases i <;> rfl

theorem arms_inj : Function.Injective arms := by
  intro p q h
  apply Equiv.Perm.ext
  intro i
  have hinj : Function.Injective outerNode := by decide
  apply hinj
  have e := congrArg (fun k : Equiv.Perm (Fin 4) => k (pinIndex (outerNode i))) h
  change arms p (pinIndex (outerNode i)) = arms q (pinIndex (outerNode i)) at e
  rw [arms_apply, arms_apply, move_outer, move_outer] at e
  exact pinIndex.injective e

theorem arms_of_cartan (π : Equiv.Perm (Fin Tag.D4.rank))
    (h : ∀ i j, Tag.D4.cartan (π i) (π j) = Tag.D4.cartan i j) :
    ∃ p, π = arms p := by
  let A : Fin 4 → Fin 4 → ℤ :=
    ![![2,0,-1,0], ![0,2,-1,0], ![-1,-1,2,-1], ![0,0,-1,2]]
  have ha : ∀ i j : Fin 4, Tag.D4.cartan i j = A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have key : ∀ k : Equiv.Perm (Fin 4), (∀ i j, A (k i) (k j) = A i j) →
      ∃ p, k = arms p := by unfold A; decide +kernel
  exact key π (fun i j => by rw [← ha, ← ha]; exact h i j)

theorem move_pin (p : S₃) (n : Node) (o : Bool) (t : F) :
    diagramHom F p (projectivePin n o t) = projectivePin (moveNode p n) o t := by
  cases n with
  | a => exact diagramHom_on_outer p 0 o t
  | b => exact diagramHom_on_outer p 1 o t
  | c => exact diagramHom_on_outer p 2 o t
  | central =>
    have h := s3Perm_mem_S3elts p
    simp only [S3elts, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_mul, map_one, MulAut.mul_apply, MulAut.one_apply, diagramHom_rotate,
        diagramHom_swap, graphRotation_pin, graphReflection_pin] <;> rfl

end Doro.Imported.Split
