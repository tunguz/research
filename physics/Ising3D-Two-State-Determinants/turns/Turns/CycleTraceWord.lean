import Turns.LeadingTrace

/-!
# Marked cyclic words

The initial position is singled out by applying the logarithmic derivative
to that factor. Its axis is fixed to zero by cyclic permutation of the axes.
The three degrees of the slow straight parameter are kept separate.
-/

namespace Turns.Leading.TraceWord

abbrev Word (n : ℕ) := Fin (n+1) → Fin 3 ⊕ Fin 3

variable {n : ℕ}

def axis : Fin 3 ⊕ Fin 3 → Fin 3 := Sum.elim id id

abbrev Rooted (n : ℕ) := {w : Word n // axis (w 0) = 0}

abbrev Index := Σ n : ℕ, Rooted n × (Fin 3 → ℕ)

def active (w : Word n) := Finset.univ.filter (fun i => (w i).isLeft)

def mkIndex (w : Word n) (d : ℕ) : TraceIndex where
  len := n+1
  active := active w
  axis := fun i => axis (w i)
  next := Equiv.addRight 1
  degree := d

def index (i : Index) := mkIndex i.2.1.val (∑ j, i.2.2 j)

@[simp] theorem index_degree (i : Index) : (index i).degree = ∑ j, i.2.2 j := rfl
@[simp] theorem index_len (i : Index) : (index i).len = i.1 + 1 := rfl

def a (w : Word n) (j : Fin 3) := (Finset.univ.filter fun i => w i = .inl j).card
def b (w : Word n) (j : Fin 3) := (Finset.univ.filter fun i => w i = .inr j).card

end Turns.Leading.TraceWord
