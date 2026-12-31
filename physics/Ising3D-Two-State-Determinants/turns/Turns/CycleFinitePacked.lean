import Turns.CycleFiniteEncoding

/-!
# Binary homogeneous tables

The first key is tracked separately so that even distant monomials only
require long integers at the top of the addition tree. The count used to
bound every digit is an independent evaluation at one.
-/

namespace Turns.CycleFinite
open Residue MvPolynomial

structure Pack where
  j : ℕ
  first : ℕ
  digits : ℕ
  mass : ℕ
  valid : Bool

def Pack.value (u : Pack) (w : ℕ) := u.digits <<< (w * u.first)

def merge (w : ℕ) (u v : Pack) : Pack :=
  let i := min u.first v.first
  ⟨u.j, i,
    (u.digits <<< (w*(u.first-i))) + (v.digits <<< (w*(v.first-i))),
    u.mass+v.mass, u.valid && v.valid && (u.j == v.j)⟩

def prod (u v : Pack) : Pack :=
  ⟨u.j+v.j, u.first+v.first, u.digits*v.digits, u.mass*v.mass, u.valid && v.valid⟩

def unitPack (k : ℕ) : Pack := ⟨0,0,k,k,true⟩

def power (u : Pack) : ℕ → Pack :=
  Nat.rec (unitPack 1) (fun _ p => prod u p)

def key (v : ℕ) := ((v%16777216)-1)/2

def mult (v : ℕ) := ((v%16777216)-1)%2+1

def singleton (j v : ℕ) : Pack :=
  let k := key v
  let c := mult v
  ⟨j,k,c,c,weight (decode j k) == j⟩

def packBatch (w j k : ℕ) : ℕ → Pack :=
  Nat.rec (motive := fun _ => ℕ → Pack) (singleton j)
    (fun _ g v => merge w (singleton j v) (g (v/16777216))) k

noncomputable def Data.pack (w j : ℕ) : Data → Pack :=
  Data.rec (packBatch w j) (fun _ _ u v => merge w u v)

/-- Arithmetic circuits with arbitrary homogeneous table leaves and explicit zero. -/
inductive Formula
  | lit (v : ℕ) (e : Exp)
  | zero (j : ℕ)
  | data (j : ℕ) (d : Data)
  | plus (p q : Formula)
  | times (p q : Formula)
  | powerOf (p : Formula) (k : ℕ)

noncomputable def Formula.pack (w : ℕ) : Formula → Pack :=
  Formula.rec (fun v e => ⟨weight e,code e,v,v,true⟩)
    (fun j => ⟨j,0,0,0,true⟩)
    (fun j d => d.pack w j)
    (fun _ _ u v => merge w u v)
    (fun _ _ u v => prod u v)
    (fun _ k u => power u k)

noncomputable section

def atomPoly (j v : ℕ) : Poly :=
  (mult v : Poly) * term (decode j (key v))

def batchPoly (j : ℕ) : ℕ → ℕ → Poly
  | 0, v => atomPoly j v
  | k+1, v => atomPoly j v + batchPoly j k (v/16777216)

def Data.poly (j : ℕ) : Data → Poly
  | .batch k v => batchPoly j k v
  | .sum l r => l.poly j + r.poly j

def Formula.poly : Formula → Poly
  | .lit v e => (v : Poly) * term e
  | .zero _ => 0
  | .data j d => d.poly j
  | .plus p q => p.poly + q.poly
  | .times p q => p.poly * q.poly
  | .powerOf p k => p.poly ^ k

def Sound (w : ℕ) (u : Pack) (p : Poly) : Prop :=
  u.valid = true → ∃ P : Polynomial ℕ, Encoded u.j P p ∧
    P.eval (2^w) = u.value w ∧ P.eval 1 = u.mass

theorem value_merge (w : ℕ) (u v : Pack) :
    (merge w u v).value w = u.value w + v.value w := by
  let i := min u.first v.first
  have hu : w*(u.first-i)+w*i = w*u.first := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (min_le_left _ _)]
  have hv : w*(v.first-i)+w*i = w*v.first := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (min_le_right _ _)]
  dsimp [i] at hu hv
  simp only [Pack.value, merge, Nat.shiftLeft_eq, add_mul, mul_assoc, ← pow_add, hu, hv]

theorem value_prod (w : ℕ) (u v : Pack) :
    (prod u v).value w = u.value w * v.value w := by
  simp only [Pack.value, prod, Nat.shiftLeft_eq, mul_add, pow_add]
  ac_rfl

theorem Sound.merge {w : ℕ} {u v : Pack} {p q : Poly} (hu : Sound w u p)
    (hv : Sound w v q) : Sound w (merge w u v) (p + q) := by
  intro h
  simp only [CycleFinite.merge, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨P,hp,ep,mp⟩ := hu h.1.1
  obtain ⟨Q,hq,eq,mq⟩ := hv h.1.2
  rw [← h.2] at hq
  exact ⟨P+Q,hp.add hq,by rw [Polynomial.eval_add,ep,eq,value_merge],
    by rw [Polynomial.eval_add,mp,mq]; rfl⟩

end
end Turns.CycleFinite
