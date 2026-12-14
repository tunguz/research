import OneGrid

/- A closed rectangle can be discarded by the norm budget, certified
with a multiplier witness, or split along one of its two axes. No
correctness property of a search or subdivision program is assumed. -/
set_option autoImplicit false
namespace PC3461.Projection.One.Grid

inductive Tree where
  | empty
  | leaf (P R X₀ V X l m n : ℕ)
  | splitS (k : ℕ) (a b : Tree)
  | splitZ (k : ℕ) (a b : Tree)

def check (band : Band) : Tree → ℕ → ℕ → ℕ → ℕ → Bool
  | .empty, a, _, b, _ => decide (1000*band.N^2 < 1000*a^2 + band.G*b^2)
  | .leaf p r x₀ v x l m n, a, s, b, z =>
      decide (z ≤ 250000) && checkLeaf band a s b z p r x₀ v x l m n
  | .splitS k l r, a, s, b, z => check band l a k b z && check band r k s b z
  | .splitZ k l r, a, s, b, z => check band l a s b k && check band r a s k z

variable {s z x v p r u w h : ℝ}

theorem cover (band : Band) (A : Profile band s z x v p r u w h)
    (tree : Tree) {s₀ S z₀ Z : ℕ} (ok : check band tree s₀ S z₀ Z = true)
    (hs : val s₀ ≤ s) (hs' : s ≤ val S) (hz : val z₀ ≤ z) (hz' : z ≤ val Z) :
    u ≤ tol ∧ w ≤ tol ∧ h ≤ tol := by
  induction tree generalizing s₀ S z₀ Z with
  | empty =>
    rw [check] at ok
    have bad := of_decide_eq_true ok
    rw [← Nat.cast_lt (α := ℝ)] at bad
    push_cast at bad
    have xs := (sq_le_sq₀ (by unfold val; positivity) A.ns).mpr hs
    have zz := (sq_le_sq₀ (by unfold val; positivity) A.nz).mpr hz
    unfold val at xs zz
    have sum := A.sz
    have nk : 0 ≤ band.k := by unfold Band.k; positivity
    have zk := mul_le_mul_of_nonneg_left zz nk
    unfold Band.limit Band.k at sum
    unfold Band.k at zk
    exfalso
    linarith only [sum,xs,zk,bad,sq_nonneg x]
  | leaf P R X₀ V X l m n =>
    rw [check,Bool.and_eq_true] at ok
    apply fromBox band A (leaf band ok.2) hs hs' hz hz'
    have upper : (Z:ℝ) ≤ 250000 := by exact_mod_cast (of_decide_eq_true ok.1)
    unfold val
    linarith only [upper]
  | splitS k l r il ir =>
    rw [check,Bool.and_eq_true] at ok
    rcases le_total s (val k) with hl | hr
    · exact il ok.1 hs hl hz hz'
    · exact ir ok.2 hr hs' hz hz'
  | splitZ k l r il ir =>
    rw [check,Bool.and_eq_true] at ok
    rcases le_total z (val k) with hl | hr
    · exact il ok.1 hs hs' hz hl
    · exact ir ok.2 hs hs' hr hz'

#print axioms cover
end PC3461.Projection.One.Grid
