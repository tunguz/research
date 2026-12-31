import Turns.ReversalPolesRad
import Turns.ReversalPolesChartPack

/-!
# Grouped chart substitutions

Collect coefficients of d^u i^v before multiplying by (h²−e²−e−1)^u
and (b²+e)^v. The arithmetic checker uses Kronecker products so the
expanded terms of the individual products need not be materialized.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad

private inductive Tree where
  | leaf
  | node (u v : ℕ) (p : Chain) (l r : Tree)

private def hash (u v : ℕ) := Nat.mod (Nat.mul (Nat.add (Nat.mul u 32) v)
    11400714819323198485) 18446744073709551616

private def insert (u v : ℕ) (t : Term) : Tree → Tree := Tree.rec
    (.node u v [t] .leaf .leaf)
    (fun a b p l r il ir =>
      bif Nat.beq u a && Nat.beq v b then .node u v (t::p) l r
      else bif Nat.blt (hash u v) (hash a b) then .node a b p il r else .node a b p l ir)

private def collect : List ℕ → Tree := List.rec Tree.leaf fun n _ tr =>
  Finite.decode (fun a b _ u e g h v c => insert u v (term a b e g h c)) n tr

private def group : Tree → Kronecker.Pairs :=
  Tree.rec [] fun u v p _ _ l r => (p,mul (power d u) (power i v)) :: (l ++ r)

private def val : Tree → Poly
  | .leaf => 0
  | .node a b p l r => ev p * ev (mul (power d a) (power i b)) + val l + val r

private theorem group_val (t : Tree) : ev (Kronecker.products (group t)) = val t := by
  induction t with
  | leaf => rfl
  | node a b p l r il ir =>
    change ev (mul (p) (mul (power d a) (power i b)) ++
      Kronecker.products (group l ++ group r)) = _
    have h : Kronecker.products (group l ++ group r) =
      Kronecker.products (group l) ++ Kronecker.products (group r) := List.flatMap_append
    rw [h, ev_append, ev_append, ev_mul, il, ir,
      ← add_assoc, val]

private theorem insert_val (u v : ℕ) (t : Term) (tr : Tree) :
    val (insert u v t tr) = evTerm t * ev (mul (power d u) (power i v)) + val tr := by
  induction tr with
  | leaf => simp [insert, val, ev]
  | node a b p l r il ir =>
    change val (bif Nat.beq u a && Nat.beq v b then Tree.node u v (t::p) l r
      else bif Nat.blt (hash u v) (hash a b) then Tree.node a b p (insert u v t l) r
      else Tree.node a b p l (insert u v t r)) = _
    cases h : Nat.beq u a && Nat.beq v b
    · cases Nat.blt (hash u v) (hash a b) <;> simp [val,il,ir] <;> ac_rfl
    · simp only [Bool.and_eq_true] at h
      obtain ⟨hu,hv⟩ := h
      have hu' := Nat.eq_of_beq_eq_true hu
      have hv' := Nat.eq_of_beq_eq_true hv
      subst a b
      simp [val,ev,add_mul,add_assoc]

private theorem collect_val (F : List ℕ) : val (collect F) = ev (restrict F) := by
  induction F with
  | nil => rfl
  | cons n F ih =>
    change val (Finite.decode (fun a b _ u e g h v c => insert u v (term a b e g h c)) n
      (collect F)) = ev (Finite.decode single n ++ restrict F)
    simp only [Finite.decode, single, insert_val, ih, ev_append, ev_times]

def grouped (F : List ℕ) : Kronecker.Pairs := group (collect F)

theorem ev_grouped (F : List ℕ) : ev (Kronecker.products (grouped F)) = ev (restrict F) :=
  (group_val _).trans (collect_val _)

theorem grouped_mem {R : ℕ → Poly} {F : List ℕ} {n : ℕ} (G : Chain)
    (B : Exp) (w k : ℕ) (hn : active n) (h18 : n ≠ 18)
    (hr : row R n = Finite.polynomial F)
    (hv : Kronecker.check B w k G (grouped F) = true) :
    ev G ∈ subIdeal R rChart := by
  rw [Kronecker.checked hv,ev_grouped]
  exact restrict_mem hn h18 hr

end Turns.Reversal.Poles.Rad
