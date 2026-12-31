import Turns.ReversalSharedUx
import Turns.ReversalSharedUxRaw
import Turns.Sparse

/-!
# Exact recentering of the shared ux chart

A sparse check of the identity between each original and recentered row
uses binomial expansion of i = b² (I + 2 b R). This permits taking only
rows before division by b⁴ as input. In particular no division by b occurs
until the first comparison proves b is nonzero.
-/
namespace Turns.Reversal.Shared.Ux
open IsUltrametricDist
variable {K : Type*} [NormedField K]

def Mon.sparse (m : Mon) : Sparse.Term :=
  (fun | .a => m.e | .x => m.t | .y => m.r | .z => m.y | .d => m.i | .H => 0, m.c)

def X.vals (x : X K) : Axis.Var → K
  | .a => x.e
  | .x => x.t
  | .y => x.r
  | .z => x.y
  | .d => x.i
  | .H => 1

theorem eval_map [CharZero K] (p : List Mon) (x : X K) :
    MvPolynomial.aeval x.vals (Sparse.ev (p.map Mon.sparse)) = eval x p := by
  induction p with
  | nil => simp [Sparse.ev, eval]
  | cons u p ih =>
    rw [List.map_cons, Sparse.ev, map_add, ih]
    simp [Sparse.evTerm, Mon.sparse, X.vals, eval, Mon.eval, Mon.bare, mul_assoc]

theorem eval_zero [CharZero K] (p : List Mon) (x : X K)
    (h : Sparse.zero (p.map Mon.sparse) = true) : eval x p = 0 := by
  rw [← eval_map, Sparse.ev_zero _ h, map_zero]

def X.original (x : X K) : X K :=
  let b := x.e * x.t
  ⟨x.e,x.t,b^2 * x.r,b^2,b^2 * (2 * b * x.r + x.i)⟩

def Mon.part (m : Mon) (k : ℕ) : Mon :=
  let a := 2*(m.r + m.y + m.i) + k
  ⟨m.c * 2^k * (m.i.choose k),m.e + a,m.t + a,m.r + k,0,m.i-k⟩

def Mon.subst (m : Mon) : List Mon := (List.range (m.i+1)).map m.part

lemma eval_subst (x : X K) (m : Mon) :
    eval x m.subst = m.eval x.original := by
  unfold eval Mon.subst
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Mon.eval, Mon.bare, X.original, mul_pow ((x.e*x.t)^2) (2*(x.e*x.t)*x.r+x.i),
    add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Mon.part, pow_add, mul_pow, pow_mul]
  ring

def Mon.scale (m : Mon) (k : ℕ) (z : ℤ) (b : ℕ) : Mon :=
  ⟨m.c * z,m.e+b,m.t+b,m.r,m.y+k,m.i⟩

lemma eval_scale (x : X K) (k : ℕ) (z : ℤ) (b : ℕ) (p : List Mon) :
    eval x (p.map (fun m => m.scale k z b)) = (z:K) * x.y^k * (x.e*x.t)^b * eval x p := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    rw [List.map_cons, show ∀ q : List Mon, eval x (m.scale k z b :: q) =
       (m.scale k z b).eval x + eval x q by simp [eval], ih]
    simp [eval,Mon.eval, Mon.bare, Mon.scale, pow_add,mul_pow]
    ring

lemma eval_append (x : X K) (p q : List Mon) :
    eval x (p ++ q) = eval x p + eval x q := by simp [eval]

lemma eval_original (x : X K) (p : List Mon) :
    eval x (p.flatMap Mon.subst) = eval x.original p := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    rw [List.flatMap_cons, eval_append, eval_subst, ih]
    simp [eval]

def difference (p l : List Mon) (z : ℤ) (k : ℕ) : List Mon :=
  p.flatMap Mon.subst ++
    ((P4.flatMap Mon.subst).map fun m => m.scale k (-z) 0) ++
    (l.map fun m => m.scale 0 (-1) 4)

noncomputable def check (p l : List Mon) (z : ℤ) (k : ℕ) : Bool :=
  Sparse.zero ((difference p l z k).map Mon.sparse)

theorem check_eq [CharZero K] {p l : List Mon} {z : ℤ} {k : ℕ}
    (h : check p l z k = true) (x : X K) :
    eval x.original p - (z:K)*x.y^k * eval x.original P4 =
      (x.e*x.t)^4 * eval x l := by
  have e := eval_zero _ x h
  rw [difference, eval_append, eval_append, eval_scale, eval_scale, eval_original,
    eval_original] at e
  simp only [Int.cast_neg, Int.cast_one,pow_zero,mul_one,neg_mul,one_mul] at e
  rw [sub_eq_add_neg]
  apply eq_of_sub_eq_zero
  rwa [sub_eq_add_neg]

end Turns.Reversal.Shared.Ux
