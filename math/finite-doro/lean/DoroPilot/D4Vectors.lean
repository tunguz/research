import Mathlib

/-! # Elementary root transformations on the split eight-dimensional quadratic space -/

namespace Doro.D4

abbrev Vector (F : Type*) := Fin 8 → F

def mate (i : Fin 8) : Fin 8 := i + 4

theorem mate_mate (i : Fin 8) : mate (mate i) = i := by fin_cases i <;> rfl

variable {F : Type*} [Field F]

def form (x : Vector F) : F := x 0*x 4 + x 1*x 5 + x 2*x 6 + x 3*x 7

def base : Vector F := ![1,0,0,0,1,0,0,0]

/-- The elementary matrix I + t(Eᵢⱼ − Eⱼ*ᵢ*) for two distinct hyperbolic pairs. -/
def step (i j : Fin 8) (t : F) (x : Vector F) : Vector F :=
  if i.val % 4 = j.val % 4 then x else fun k =>
    if k = i then x k + t*x j else if k = mate j then x k - t*x (mate i) else x k

theorem step_add (i j : Fin 8) (t u : F) (x : Vector F) :
    step i j t (step i j u x) = step i j (t+u) x := by
  by_cases h : i.val % 4 = j.val % 4
  · simp [step,h]
  have ne : i ≠ j := by rintro rfl; exact h rfl
  have n1 : mate i ≠ i := by fin_cases i <;> decide
  have n2 : j ≠ mate j := by fin_cases j <;> decide
  have n3 : mate i ≠ mate j := fun e => ne (by simpa [mate_mate] using congrArg mate e)
  funext k
  by_cases e : k = i
  · subst k; simp [step,h,ne.symm,n2]; ring
  · by_cases e' : k = mate j
    · simp [step,h,e',n1,n3,(e' ▸ e : mate j ≠ i)]; ring
    · simp [step,h,e,e']

theorem step_zero (i j : Fin 8) (x : Vector F) : step i j 0 x = x := by
  ext k; simp [step]

theorem form_step (i j : Fin 8) (t : F) (x : Vector F) : form (step i j t x) = form x := by
  fin_cases i <;> fin_cases j <;> simp [form,step,mate,Fin.reduceFinMk] <;> ring

def stepPerm (i j : Fin 8) (t : F) : Equiv.Perm (Vector F) where
  toFun := step i j t
  invFun := step i j (-t)
  left_inv x := by rw [step_add, neg_add_cancel, step_zero]
  right_inv x := by rw [step_add, add_neg_cancel, step_zero]

/-- The split elementary orthogonal group on four hyperbolic pairs, in its vector action. -/
def elementary (F : Type*) [Field F] : Subgroup (Equiv.Perm (Vector F)) :=
  Subgroup.closure {g | ∃ (i j : Fin 8) (t : F), g = stepPerm i j t}

def root (i j : Fin 8) (t : F) : elementary F :=
  ⟨stepPerm i j t, Subgroup.subset_closure ⟨i,j,t,rfl⟩⟩

inductive Node | central | a | b | c
  deriving DecidableEq

instance : Fintype Node := ⟨{.central,.a,.b,.c}, by intro n; cases n <;> decide⟩

def Node.rotate : Node → Node
  | .central => .central | .a => .b | .b => .c | .c => .a

def Node.swap : Node → Node
  | .central => .central | .a => .a | .b => .c | .c => .b

/-- In hyperbolic coordinates these four directed roots have Cartan diagram D₄.
The signs of the root parameters fix the pinning for the diagram action. -/
def pinPair (node : Node) (opposite : Bool) : Fin 8 × Fin 8 :=
  let p : Fin 8 × Fin 8 := match node with
    | .central => (1,2) | .a => (2,7) | .b => (5,4) | .c => (4,1)
  if opposite then (p.2,p.1) else p

def pinRoot (node : Node) (opposite : Bool) (t : F) : elementary F :=
  root (pinPair node opposite).1 (pinPair node opposite).2 t

end Doro.D4
