import Turns.ReversalFiniteKernel

/-! # Collecting packed polynomial rows by the four heavy indices -/

namespace Turns.Reversal.Conv
open Polynomial

inductive Tree (R : Type) where
  | leaf
  | node (k : ℕ) (v : R) (l r : Tree R)

def lt (k j : ℕ) := Nat.blt (Nat.mod (Nat.mul k 3571) 104729)
                              (Nat.mod (Nat.mul j 3571) 104729)
noncomputable def Tree.put {R : Type} [Add R] (k : ℕ) (v : R) : Tree R → Tree R :=
  Tree.rec (.node k v .leaf .leaf) (fun j w l r il ir =>
    bif Nat.beq k j then .node j (v + w) l r
    else bif lt k j then .node j w il r else .node j w l ir)

def Tree.map {R S : Type} (f : R → S) : Tree R → Tree S
  | .leaf => .leaf
  | .node k v l r => .node k (f v) (l.map f) (r.map f)

theorem Tree.map_put {R S : Type} [Add R] [Add S] (f : R → S)
    (hf : ∀ x y, f (x+y) = f x + f y) (k : ℕ) (v : R) (t : Tree R) :
    (t.put k v).map f = (t.map f).put k (f v) := by
  induction t with
  | leaf => rfl
  | node j w l r il ir =>
    cases a : Nat.beq k j <;> cases b : lt k j <;>
      simp only [put, map, a,b,hf, Bool.cond_true, Bool.cond_false] at il ir ⊢ <;> simp only [il, ir]

def Tree.fold {R S : Type} [AddMonoid S] (f : ℕ → R → S) : Tree R → S
  | .leaf => 0
  | .node k v l r => f k v + l.fold f + r.fold f

theorem Tree.fold_put {R S : Type} [Add R] [AddCommMonoid S] (f : ℕ → R → S)
    (hf : ∀ j x y, f j (x+y) = f j x + f j y) (k : ℕ) (v : R) (t : Tree R) :
    (t.put k v).fold f = f k v + t.fold f := by
  induction t with
  | leaf => simp [put,fold]
  | node j w l r il ir =>
    cases a : Nat.beq k j
    · cases b : lt k j <;>
        simp [put, fold, a,b] at il ir ⊢ <;>
        first | rw [il]; ac_rfl | rw [ir]; ac_rfl
    · have e : k = j := Nat.eq_of_beq_eq_true a
      subst k
      simp [put,fold,hf,add_assoc]

abbrev Blk := ℕ × ℕ
abbrev Input := List Blk
abbrev Product := Blk × Blk
abbrev Log := List Product
def key (u : Product) := u.1.1 + u.2.1
noncomputable def collect {R : Type} [Add R] (f : Product → R) : Log → Tree R :=
  List.rec Tree.leaf (fun u _ t => t.put (key u) (f u))

noncomputable def poly (u : Product) := Pack.unpack u.1.2 * Pack.unpack u.2.2
def encoded (u : Product) := u.1.2 * u.2.2
def mass (u : Product) := (u.1.2 % 4294967295) * (u.2.2 % 4294967295)

theorem eval_collect (L : Log) (h : ∀ u ∈ L, (poly u).eval 4294967296 = encoded u) :
    (collect poly L).map (eval 4294967296) = collect encoded L := by
  induction L with
  | nil => rfl
  | cons u tail ih =>
    change ((collect poly tail).put (key u) (poly u)).map _ = (collect encoded tail).put (key u) (encoded u)
    rw [Tree.map_put _ (fun _ _ => eval_add) _ _ _, h u (by simp),
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem fold_collect {S : Type} [AddCommMonoid S] (f : ℕ → Row → S)
    (hf : ∀ j x y, f j (x+y) = f j x + f j y) (L : Log) :
    (collect poly L).fold f = (L.map (fun u => f (key u) (poly u))).sum := by
  induction L with
  | nil => rfl
  | cons u tail ih =>
    change ((collect poly tail).put (key u) (poly u)).fold _ = _
    rw [Tree.fold_put _ hf, ih, List.map_cons, List.sum_cons]

end Turns.Reversal.Conv
