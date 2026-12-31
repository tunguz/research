import Turns.ReversalPolesChartKronecker

/-!
# Balanced Kronecker evaluation

Sparse monomials are merged in a binary stack, with the lowest exponent
factored out of each block. This keeps the integer operands small until
the final merges for sorted data. The proof allows arbitrary input order.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad.Kronecker
open Polynomial

structure Chunk where
  offset : ℕ
  bits : ℕ

def Chunk.value (u : Chunk) (w : ℕ) := u.bits <<< (w*u.offset)

def merge (w : ℕ) (u v : Chunk) : Chunk :=
  let i := min u.offset v.offset
  ⟨i, (u.bits <<< (w*(u.offset-i))) + (v.bits <<< (w*(v.offset-i)))⟩

theorem value_merge (w : ℕ) (u v : Chunk) :
    (merge w u v).value w = u.value w + v.value w := by
  let i := min u.offset v.offset
  have hu : w*(u.offset-i)+w*i = w*u.offset := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (min_le_left _ _)]
  have hv : w*(v.offset-i)+w*i = w*v.offset := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (min_le_right _ _)]
  dsimp [i] at hu hv
  simp only [Chunk.value, merge, Nat.shiftLeft_eq, add_mul, mul_assoc, ← pow_add, hu, hv]

abbrev Stack := List (Option Chunk)

def push (w : ℕ) : Stack → Chunk → Stack :=
  List.rec (motive := fun _ => Chunk → Stack)
    (fun x => [some x]) fun s t k x =>
      match s with
      | none => some x :: t
      | some y => none :: k (merge w x y)

def stackVal (w : ℕ) : Stack → ℕ :=
  List.rec 0 fun s _ n => match s with
  | none => n
  | some y => y.value w + n

theorem stackVal_push (w : ℕ) (s : Stack) (x : Chunk) :
    stackVal w (push w s x) = x.value w + stackVal w s := by
  induction s generalizing x with
  | nil => rfl
  | cons y t ih =>
    cases y with
    | none => rfl
    | some y =>
      change stackVal w (push w t (merge w x y)) = x.value w + (y.value w + stackVal w t)
      rw [ih,value_merge,add_assoc]

def pack (B : Exp) (w : ℕ) : Chain → Stack :=
  List.rec [] fun t _ s => push w s ⟨index B t.1, t.2⟩

def number (B : Exp) (w : ℕ) (v : Chain) := stackVal w (pack B w v)

theorem number_eq (B : Exp) (w : ℕ) (v : Chain) :
    number B w v = (poly B v).eval (2^w) := by
  induction v with
  | nil => exact eval_zero.symm
  | cons t v ih =>
    change stackVal w (push w (pack B w v) ⟨index B t.1,t.2⟩) =
      (monomial (index B t.1) t.2 + poly B v).eval (2^w)
    unfold number at ih
    rw [stackVal_push,ih,eval_add,eval_monomial]
    simp only [Chunk.value,Nat.shiftLeft_eq,pow_mul]

def mass : Chain → ℕ := List.rec 0 fun t _ m => Nat.add t.2 m

theorem mass_eq (B : Exp) (v : Chain) : mass v = (poly B v).eval 1 := by
  induction v with
  | nil => exact eval_zero.symm
  | cons t v ih =>
    change t.2 + mass v = (monomial (index B t.1) t.2 + poly B v).eval 1
    rw [ih,eval_add,eval_monomial,one_pow,mul_one]

abbrev Pairs := List (Chain × Chain)

def products (ps : Pairs) := ps.flatMap fun t => mul t.1 t.2

def productsFit (B : Exp) (ps : Pairs) : Bool :=
  ps.all (fun t => decide (bound t.1 + bound t.2 ≤ B))

theorem covers_products {B : Exp} {ps : Pairs} (hp : productsFit B ps = true) :
    Covers B (products ps) := by
  intro t ht
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
  exact covers_mul (u := u.1) (v := u.2) (of_decide_eq_true (List.all_eq_true.mp hp u hu)) t ht

def dots (f : Chain → ℕ) : Pairs → ℕ :=
  List.rec 0 fun t _ s => Nat.add (Nat.mul (f t.1) (f t.2)) s

theorem dots_eq {B : Exp} {z : ℕ} {f : Chain → ℕ}
    (hf : ∀ v, f v = (poly B v).eval z) (ps : Pairs) :
    dots f ps = (poly B (products ps)).eval z := by
  induction ps with
  | nil => exact eval_zero.symm
  | cons t ps ih =>
    change f t.1 * f t.2 + dots f ps =
      (poly B (mul t.1 t.2 ++ products ps)).eval z
    rw [hf,hf,ih,poly_append,poly_mul,eval_add,eval_mul]

def check (B : Exp) (w n : ℕ) (target : Chain) (ps : Pairs) : Bool :=
  let t := neg target
  Nat.ble 2 w && decide (bound t ≤ B) && productsFit B ps &&
    Nat.blt (mass t + dots mass ps) (2^w) &&
    CycleFinite.maskCheck w n (number B w t + dots (number B w) ps)

theorem checked {B : Exp} {w n : ℕ} {target : Chain} {ps : Pairs}
    (h : check B w n target ps = true) : ev target = ev (products ps) := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw,ht⟩,hs⟩,hc⟩,hm⟩ := h
  have hv : Covers B (neg target ++ products ps) :=
    covers_append (fun x hx => (covers_bound _ x hx).trans ht) (covers_products hs)
  rw [mass_eq B,dots_eq (mass_eq B),← eval_add,← poly_append] at hc
  rw [number_eq,dots_eq (number_eq B w),← eval_add,← poly_append] at hm
  have he := restore_zero hv (CycleFinite.three_dvd_of_mask hw
    (fun i => (CycleFinite.coeff_le_eval_one _ i).trans_lt hc) hm)
  rw [ev_append,ev_neg,neg_add_eq_zero] at he
  exact he

end Turns.Reversal.Poles.Rad.Kronecker
