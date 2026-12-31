import Turns.SparseBase

/-!
# Checking sparse polynomial cancellations in the kernel

Pairing the six exponents gives one unbounded natural key. A binary tree
collects integer coefficients. Its branch order mixes the keys so that
repeated products of ordered lists usually give a shallow tree. Soundness
uses only equality of the original keys. In particular arbitrary collisions
in the branch order are harmless.
-/

noncomputable section
namespace Turns.Sparse

/- The key function uses kernel primitives. At a fixed sum, the first
coordinate recovers the pair. The intervals for different sums are disjoint. -/
private def pair (a b : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add a b) (Nat.add a b)) a

private lemma pair_lt {a b c d : ℕ} (h : a + b < c + d) : pair a b < pair c d := by
  change (a + b) * (a + b) + a < (c + d) * (c + d) + c
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul, Nat.mul_succ] at hh
  omega

private lemma pair_inj {a b c d : ℕ} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rcases lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
  · exact False.elim ((pair_lt hlt).ne h)
  · change (a + b) * (a + b) + a = (c + d) * (c + d) + c at h
    rw [heq] at h
    omega
  · exact False.elim ((pair_lt hgt).ne h.symm)

private def pack (f : Axis.Var → ℕ) : ℕ :=
  pair (pair (pair (f .a) (f .x)) (f .y))
    (pair (pair (f .z) (f .d)) (f .H))

private theorem pack_injective : Function.Injective pack := by
  intro f g h
  obtain ⟨h₁,h₂⟩ := pair_inj h
  obtain ⟨h₃,h₄⟩ := pair_inj h₁
  obtain ⟨h₅,h₆⟩ := pair_inj h₂
  obtain ⟨ha,hx⟩ := pair_inj h₃
  obtain ⟨hz,hd⟩ := pair_inj h₅
  funext i
  cases i <;> assumption

private def unpack := Function.invFun pack

private theorem unpack_pack (f : Axis.Var → ℕ) : unpack (pack f) = f :=
  Function.leftInverse_invFun pack_injective f

/- Multiplicative hashing modulo 2^64 is used only to choose branches.
The key stored and compared for equality always has full precision. -/
private def orderKey (k : ℕ) : ℕ :=
  Nat.mod (Nat.mul k 11400714819323198485) 18446744073709551616

private inductive Tree where
  | leaf
  | node (k : ℕ) (v : ℤ) (l r : Tree)

/- Primitive recursors keep the kernel reduction small by avoiding auxiliary
course-of-values data at every node. -/
private def insert (k : ℕ) (v : ℤ) : Tree → Tree := Tree.rec
  (.node k v .leaf .leaf)
  (fun j w l r il ir =>
    bif Nat.beq k j then .node j (Int.add v w) l r
    else bif Nat.blt (orderKey k) (orderKey j) then .node j w il r else .node j w l ir)

private def collect : Poly → Tree :=
  List.rec Tree.leaf fun t _ tr => insert (pack t.1) t.2 tr

private def allZero : Tree → Bool :=
  Tree.rec true fun _ v _ _ l r => v == 0 && l && r

/-- Check that the sum of the coefficients of each monomial vanishes. -/
def zero (s : Poly) : Bool := allZero (collect s)

private def val : Tree → Axis.Poly
  | .leaf => 0
  | .node k v l r => evTerm (unpack k, v) + val l + val r

private theorem evTerm_add (f : Axis.Var → ℕ) (v w : ℤ) :
    evTerm (f, v + w) = evTerm (f, v) + evTerm (f, w) := by
  simp only [evTerm, Int.cast_add, add_mul]

private theorem insert_val (k : ℕ) (v : ℤ) (t : Tree) :
    val (insert k v t) = evTerm (unpack k, v) + val t := by
  induction t with
  | leaf => simp [insert, val]
  | node j w l r il ir =>
    change val (bif Nat.beq k j then .node j (Int.add v w) l r else
      bif Nat.blt (orderKey k) (orderKey j) then .node j w (insert k v l) r
      else .node j w l (insert k v r)) = _
    cases h : Nat.beq k j
    · cases Nat.blt (orderKey k) (orderKey j) <;> simp [val, il, ir] <;> ac_rfl
    · have he : k = j := Nat.eq_of_beq_eq_true h
      subst j
      change val (.node k (v + w) l r) = _
      simp [val, evTerm_add, add_assoc]

private theorem collect_val (s : Poly) : val (collect s) = ev s := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    change val (insert (pack u.1) u.2 (collect s)) = _
    rw [insert_val, unpack_pack, ih, ev, Prod.mk.eta]

private theorem val_zero (t : Tree) (h : allZero t = true) : val t = 0 := by
  induction t with
  | leaf => rfl
  | node k v l r il ir =>
    change (v == 0 && allZero l && allZero r) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [val, evTerm, h.1.1, il h.1.2, ir h.2]

theorem ev_zero (s : Poly) (h : zero s = true) : ev s = 0 := by
  rw [← collect_val]
  exact val_zero _ h

end Turns.Sparse
