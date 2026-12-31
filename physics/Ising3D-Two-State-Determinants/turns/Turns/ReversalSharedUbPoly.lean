import Turns.ReversalSharedUxWeight

/-!
# Sparse polynomial arithmetic for weighted differences

All polynomial checks are by reduction. The ordering used in collecting
terms affects performance only. Each merge tests equality of all exponents.
-/
namespace Turns.Reversal.Ub
open Shared.Ux (Mon X eval)
variable {K : Type*} [NormedField K]

abbrev Poly := List Mon

def prodM (u v : Mon) : Mon := ⟨u.c*v.c,u.e+v.e,u.t+v.t,u.r+v.r,u.y+v.y,u.i+v.i⟩

def times (u : Mon) (q : Poly) : Poly := q.map (prodM u)

def mulP (p q : Poly) : Poly := p.flatMap fun u => times u q

def factor (c : ℤ) (d : ℕ) : Mon := ⟨c,d,0,0,0,0⟩

def scale (c : ℤ) (d : ℕ) (q : Poly) := times (factor c d) q

lemma eval_cons (x : X K) (u : Mon) (v : Poly) : eval x (u::v) = u.eval x + eval x v := by
  simp [eval]

lemma eval_append (x : X K) (u v : Poly) : eval x (u ++ v) = eval x u + eval x v := by
  simp [eval]

lemma eval_times (x : X K) (u : Mon) (p : Poly) :
    eval x (times u p) = u.eval x * eval x p := by
  induction p with
  | nil => simp [times, eval]
  | cons v p ih =>
    change eval x (prodM u v :: times u p) = _
    rw [eval_cons, ih, eval_cons, mul_add]
    congr 1
    simp [prodM, Mon.eval, Mon.bare, pow_add]
    ring

lemma eval_scale (x : X K) (c : ℤ) (d : ℕ) (p : Poly) :
    eval x (scale c d p) = (c : K) * x.e^d * eval x p := by
  rw [scale, eval_times]
  simp [factor, Mon.eval, Mon.bare]

lemma eval_mulP (x : X K) (p q : Poly) :
    eval x (mulP p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mulP, eval]
  | cons u p ih =>
    rw [mulP,List.flatMap_cons,eval_append,eval_times,← mulP,ih,eval_cons, add_mul]

private inductive Tree where
  | leaf
  | node (m : Mon) (l r : Tree)

private def key (u : Mon) : ℕ :=
  ((u.e + 64 * (u.t + 64 * (u.r + 64 * u.i))) * 11400714819323198485) % 18446744073709551616

private noncomputable def insert (u : Mon) : Tree → Tree := Tree.rec
    (.node u .leaf .leaf)
    (fun v l r il ir =>
      if u.e = v.e ∧ u.t = v.t ∧ u.r = v.r ∧ u.y = v.y ∧ u.i = v.i then
        .node {u with c := u.c + v.c} l r
      else bif Nat.blt (key u) (key v) then .node v il r else .node v l ir)

private noncomputable def collectTree : Poly → Tree :=
  List.rec Tree.leaf fun u _ tr => insert u tr

private noncomputable def entries : Tree → Poly :=
  Tree.rec [] (fun v _ _ a b => if v.c = 0 then a ++ b else v :: (a ++ b))

noncomputable def collect (p : Poly) : Poly := entries (collectTree p)

private theorem eval_node (x : X K) (v : Mon) (l r : Tree) :
    eval x (entries (.node v l r)) =
      v.eval x + (eval x (entries l) + eval x (entries r)) := by
  change eval x (if v.c = 0 then entries l ++ entries r else v :: (entries l ++ entries r)) = _
  split
  next he => simp only [eval_append, Mon.eval, he, Int.cast_zero, zero_mul, zero_add]
  next => rw [eval_cons,eval_append]

private theorem eval_insert (x : X K) (u : Mon) (p : Tree) :
    eval x (entries (insert u p)) = u.eval x + eval x (entries p) := by
  induction p with
  | leaf =>
    change eval x (entries (.node u .leaf .leaf)) = _
    rw [eval_node]
    change u.eval x + (eval x [] + eval x []) = u.eval x + eval x []
    simp [eval]
  | node v l r il ir =>
    rw [eval_node]
    change eval x (entries (if u.e = v.e ∧ u.t = v.t ∧ u.r = v.r ∧ u.y = v.y ∧ u.i = v.i then
      .node {u with c := u.c + v.c} l r else bif Nat.blt (key u) (key v) then
      .node v (insert u l) r else .node v l (insert u r))) = _
    split
    next h =>
      obtain ⟨he,ht,hr,hy,hi⟩ := h
      rw [eval_node]
      simp only [Mon.eval, Mon.bare, he,ht,hr,hy,hi,Int.cast_add,add_mul,add_assoc]
    next =>
      cases Nat.blt (key u) (key v) <;> simp only [Bool.cond_true,Bool.cond_false,eval_node,il,ir] <;> ac_rfl

lemma eval_collect (x : X K) (p : Poly) : eval x (collect p) = eval x p := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    change eval x (entries (insert u (collectTree p))) = _
    rw [eval_insert,eval_cons]
    exact congrArg (u.eval x + ·) ih

end Turns.Reversal.Ub
