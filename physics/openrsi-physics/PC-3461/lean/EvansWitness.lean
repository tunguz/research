import EvansPacket
import EvansLiteral

/-! The statement checked for one of the overlapping-at-a-point pieces.
Each of five columns has 20 independently approximated components. -/
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
namespace PC3461.Evans.Pack

abbrev Values := Fin 5 → Row

def edge (c : ℕ) (left : Bool) : ℤ :=
  if left then (if c = 0 then 0 else -1) else 1

def segment (c m : ℕ) (a : Grid) (g : Row) (p l r : Values) : Prop :=
  ∀ j, check c m a g (p j) ∧ ∀ i,
    endpoint radix 232 offset (p j i) (edge c true) = l j i ∧
    endpoint radix 232 offset (p j i) 1 = r j i

instance (c m : ℕ) (a : Grid) (g : Row) (p l r : Values) :
    Decidable (segment c m a g p l r) := by unfold segment; infer_instance

def Piece (c m : ℕ) (a : Grid) (g : Row) (l r : Values) : Prop :=
  ∃ p, segment c m a g p l r

theorem edge_spec (c : ℕ) : |edge c true| ≤ 1 := by
  simp only [edge, ↓reduceIte]
  split <;> decide

theorem segment_edges {c m : ℕ} {a : Grid} {g : Row} {p l r : Values}
    (h : segment c m a g p l r) (j : Fin 5) (i : Fin 20) :
    (trial (p j) i).eval (edge c true) = l j i ∧ (trial (p j) i).eval 1 = r j i := by
  have hf := (h j).1.1
  have hv {x : ℤ} (hx : |x| ≤ 1) := endpoint_spec (b := radix)
    (by decide : 2*(232*offset)+1 < radix) (trial_bound hf i) hx
  have ht := (h j).2 i
  rw [← eval_trial hf i, hv (edge_spec c), hv (by decide : |(1:ℤ)| ≤ 1)] at ht
  exact ht

#print axioms segment_edges
end PC3461.Evans.Pack
