import EvansSample

/-! Coefficient tables in the physical y and z coordinates. Each
differential equation has the form x² f Y' = A Y. At the outer end
A contains a factor x. All vectors retain the collar scalings. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace PC3461.Evans.Pack

def freqDen : Side → ℕ
  | .inner => 125000
  | .outer => 16

def leadingNum : Side → Fin 20 → Fin 20 → ℤ
  | .inner, i, j =>
    if i = j then -5130
    else if i.val+10 = j.val then 5130
    else if i = 10 then (if j = 4 then -1625 else if j = 7 then -3900 else 0)
    else if i = 14 then (if j = 4 then 3420 else if j = 7 then -4104 else 0)
    else if i = 17 then (if j = 4 then -1425 else if j = 7 then 1710 else 0)
    else if 15 ≤ i.val ∧ j.val+10 = i.val then 5130 else 0
  | .outer, i, j =>
    if i.val < 10 then (if i = j then -2 else if i.val+10 = j.val then -1 else 0) else 0

def baseNat (n : ℕ) : ℕ := if h : n < 16 then Arb.base ⟨n,h⟩ else 0

def earlier (n : ℕ) := if n = 0 then 0 else baseNat (n-1)
def reverseBase (n : ℕ) := if n ≤ 15 then baseNat (15-n) else 0

def denForm : Side → Fin 18 → Form
  | .inner, l => ⟨baseNat 0, [(baseNat l.val,0), (earlier l.val,1)]⟩
  | .outer, l => ⟨baseNat 15, [(reverseBase l.val,0)]⟩

def headForm (b : Side) (i j : Fin 20) (l : Fin 18) : Form :=
  match b with
  | .inner => Form.scale ⟨5130*baseNat 0, [(baseNat l.val,2), (earlier l.val,0)]⟩
      (leadingNum .inner i j)
  | .outer => (denForm .outer l).scale (leadingNum .outer i j)

def selectRow (j : Fin 20) : Arb.Row → Terms
  | [] => []
  | a :: z => if a.column = j then (a.num,a.kind) :: selectRow j z else selectRow j z

def sparse : Side → Fin 17 → Fin 20 → Arb.Row
  | .inner => Arb.inner
  | .outer => Arb.outer

def divisor : Side → Fin 17 → ℕ
  | .inner => Arb.innerDen
  | .outer => Arb.outerDen

def correction (b : Side) (i j : Fin 20) (l : Fin 17) : Form :=
  Form.scale ⟨divisor b l,selectRow j (sparse b l i)⟩ (↑((freqDen b)^(l.val+1) : ℕ))

def tailForm (b : Side) (i j : Fin 20) : Fin 18 → Form :=
  Fin.cons Form.zero (correction b i j)

def numForm (b : Side) (i j : Fin 20) (l : Fin 18) : Form :=
  (headForm b i j l).plus (tailForm b i j l)

def fullG (b : Side) : Fin 20 → Form :=
  Fin.cons Form.zero (Fin.cons Form.zero (denForm b))

def fullA (b : Side) (i j : Fin 20) : Fin 20 → Form :=
  match b with
  | .inner => Fin.snoc (Fin.snoc (numForm .inner i j) Form.zero) Form.zero
  | .outer => Fin.cons Form.zero (Fin.snoc (numForm .outer i j) Form.zero)

def GridTest (b : Side) (f : Sample) (a : Grid) (g : Row) :=
  (∀ k, (fullG b k).ok f (g k)) ∧
    ∀ i j k, (fullA b i j k).ok f (a i j k)

instance (b : Side) (f : Sample) (a : Grid) (g : Row) :
    Decidable (GridTest b f a g) := by unfold GridTest; infer_instance

theorem tail_pos (b : Side) (i j : Fin 20) (l : Fin 18) : 0 < (tailForm b i j l).den := by
  cases l using Fin.cases with
  | zero => exact Nat.zero_lt_one
  | succ t =>
    rw [tailForm, Fin.cons_succ]
    cases b
    · exact Arb.inner_pos t
    · exact Arb.outer_pos t

theorem head_pos (b : Side) (i j : Fin 20) (l : Fin 18) : 0 < (headForm b i j l).den := by
  cases b <;> exact of_decide_eq_true rfl

#print axioms tail_pos
#print axioms head_pos
end PC3461.Evans.Pack
