import Turns.ReversalFiniteTree
import Turns.ReversalFiniteDigits

/-! # Checking a homogeneous identity modulo three in the kernel -/

noncomputable section
namespace Turns.Reversal.Conv
open Polynomial

def Tree.ok : Tree ℕ → Bool :=
  Tree.rec true fun _ n _ _ l r => clear n && l && r

def value (u : Product) := decode 32 (key u) (poly u)
def v (u : Log) := (u.map value).sum

theorem Tree.ok_zero (t : Tree Row) (h : (t.map (eval 4294967296)).ok = true)
    (hb : t.fold (fun _ p => p.eval 1) < 4294967296) :
    t.fold (fun k p => decode 32 k p) = 0 := by
  induction t with
  | leaf => rfl
  | node k p l r hl hr =>
    change (clear (p.eval 4294967296) && (l.map (eval 4294967296)).ok &&
      (r.map (eval 4294967296)).ok) = true at h
    simp only [Bool.and_eq_true] at h
    rw [fold] at hb
    rw [fold, clear_decode h.1.1 (by omega) k, hl h.1.2 (by omega), hr h.2 (by omega)]
    simp

theorem check_zero (L : Log)
    (he : ∀ u ∈ L, (poly u).eval 4294967296 = encoded u)
    (hm : ∀ u ∈ L, (poly u).eval 1 = mass u)
    (hb : (L.map mass).sum < 4294967296)
    (hc : (collect encoded L).ok = true) : v L = 0 := by
  rw [← eval_collect _ he] at hc
  have ht : (collect poly L).fold (fun _ p => p.eval 1) < 4294967296 := by
    rw [fold_collect _ (fun _ _ _ => eval_add)]
    rwa [List.map_congr_left hm]
  have hv := Tree.ok_zero _ hc ht
  rw [fold_collect _ (fun _ _ _ => map_add _ _ _)] at hv
  exact hv

structure Equation where
  w : ℕ
  a : Input
  b : Input

def valid (w : ℕ) (a : Input) := a.all fun x => good w x.1 x.2
def Equation.valid (e : Equation) : Bool :=
  (e.w ≤ 32) && Conv.valid e.w e.a && Conv.valid (32-e.w) e.b

def Equation.products (e : Equation) : Log :=
  e.a.flatMap fun x => e.b.map fun y => (x,y)

def ep (w : ℕ) (x : Blk) := decode w x.1 (Pack.unpack x.2)
def evaluate (w : ℕ) (a : Input) := (a.map (ep w)).sum
def Equation.left (e : Equation) := evaluate e.w e.a
def Equation.right (e : Equation) := evaluate (32-e.w) e.b

theorem Equation.spec {e : Equation} (h : e.valid = true) {u : Product}
    (hu : u ∈ e.products) :
    e.w ≤ 32 ∧ good e.w u.1.1 u.1.2 = true ∧ good (32-e.w) u.2.1 u.2.2 = true := by
  simp only [Equation.valid, Conv.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hb,rfl⟩ := List.mem_map.mp hy
  exact ⟨h.1.1,h.1.2 x hx,h.2 y hb⟩

theorem Equation.ev {e : Equation} (h : e.valid = true) :
    v e.products = e.left * e.right := by
  have he : ∀ u ∈ e.products, value u = ep e.w u.1 * ep (32-e.w) u.2 := by
    intro u hu
    obtain ⟨hw,hx,hy⟩ := e.spec h hu
    exact decode_mul (Nat.add_sub_of_le hw) _ _ (good_deg hx) (good_deg hy)
  rw [v, List.map_congr_left he]
  have mul (z : Poly) (L : Input) :
      (L.map (fun x => z * ep (32-e.w) x)).sum = z * (L.map (ep (32-e.w))).sum := by
    induction L with
    | nil => simp
    | cons x t ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  simp only [products, List.map_flatMap, Function.comp_def, left, right, evaluate, List.map_map]
  generalize e.a = a
  induction a with
  | nil => simp
  | cons x t ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih, add_mul]
    rw [mul]

def bundle (E : List Equation) := E.flatMap Equation.products

theorem bundle_ev {E : List Equation} (h : E.all Equation.valid = true) :
    v (bundle E) = (E.map fun e => e.left * e.right).sum := by
  induction E with
  | nil => rfl
  | cons e t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    change v (e.products ++ bundle t) = _
    rw [v, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact congrArg₂ (· + ·) (e.ev h.1) (ih h.2)

theorem bundle_spec {E : List Equation} (h : E.all Equation.valid = true)
    {u : Product} (hu : u ∈ bundle E) :
    (poly u).eval 4294967296 = encoded u ∧ (poly u).eval 1 = mass u := by
  obtain ⟨e,he,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨_,hx,hy⟩ := e.spec (List.all_eq_true.mp h _ he) hu
  rw [poly, eval_mul, eval_mul, good_size hx, good_size hy, good_mass hx, good_mass hy]
  exact ⟨rfl,rfl⟩

def check (E : List Equation) : Bool :=
  E.all Equation.valid && ((bundle E).map mass).sum < 4294967296 &&
    (collect encoded (bundle E)).ok

theorem checked {E : List Equation} (h : check E = true) :
    (E.map fun e => e.left * e.right).sum = 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← bundle_ev h.1.1]
  exact check_zero _ (fun _ hu => (bundle_spec h.1.1 hu).1)
    (fun _ hu => (bundle_spec h.1.1 hu).2) h.1.2 h.2

end Turns.Reversal.Conv
