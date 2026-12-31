import Turns.ReversalStraightMark
import Turns.ReversalStraightInactive

/-!
# Laurent representatives of the normalized straight tensor

The phase inverses are geometric sums in ρ truncated at an arbitrary N.
No truncation in the active phase variables is required here. They live
in the arbitrary coefficient ring K, along with x, its inverse and 1/2.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open Finset Tensor

variable {K : Type*} [CommRing K]
variable {m : Finset (Fin 3)} {a b c : ℤ} {f g : Rep K}

def C (x : K) : Rep K := AddMonoidAlgebra.single 0 x
def param (i : Fin 6) : Rep K := AddMonoidAlgebra.single (Pi.single i 1,0,0) 1
def tau : Rep K := AddMonoidAlgebra.single (0,1,0) 1
def axis (i : Fin 3) (a : ℤ) : Rep K := AddMonoidAlgebra.single (0,0,Pi.single i a) 1
def price (m : Finset (Fin 3)) (i : Fin 3) : ℤ := if i ∈ m then 2 else 0

theorem Good.C (x : K) : Good m 0 (Mark.C x) := Good.const x

theorem price_bounds (m : Finset (Fin 3)) (i : Fin 3) :
    0 ≤ price m i ∧ price m i ≤ 2 := by unfold price; split <;> decide

theorem axis_cancel (i : Fin 3) : (axis i 1 : Rep K)*axis i (-1) = 1 := by
  rw [axis,axis,AddMonoidAlgebra.single_mul_single,one_mul]
  change AddMonoidAlgebra.single (_,_,_) (1:K) = AddMonoidAlgebra.single 0 1
  congr 1
  ext j <;> simp [Pi.single_apply] ; split <;> simp

theorem wt_single (i : Fin 6) : weight (Pi.single i 1) = wt i := by
  rw [weight,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem Good.L (i : Fin 3) (a : ℤ) :
    Good m (a*price m i) (axis i a : Rep K) := by
  apply Good.single
  · have hs : (∑ j ∈ m, (Pi.single i a : Fin 3 → ℤ) j) = if i ∈ m then a else 0 := by
      simp [Pi.single_apply]
    simp only [cost,weight,Pi.zero_apply,mul_zero,sum_const_zero,Nat.cast_zero,zero_add,hs,price]
    split <;> omega
  · simp [weight]

theorem Good.L_pos (i : Fin 3) : Good m (price m i) (axis i 1 : Rep K) := by
  simpa using (Good.L (K:=K) (m:=m) i 1)

theorem Good.L_zero (i : Fin 3) : Good m 0 (axis i 1 : Rep K) :=
  (Good.L_pos i).weaken (price_bounds m i).1

theorem Good.L_inv (i : Fin 3) : Good m (-price m i) (axis i (-1) : Rep K) := by
  simpa using (Good.L (K:=K) (m:=m) i (-1))

theorem Bound.tau : Bound m 1 (tau : Rep K) := by
  intro d hd
  rw [Mark.tau,AddMonoidAlgebra.coeff_single] at hd
  have he : d = (0,1,0) := mem_singleton.mp
    (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hd))
  simp [he,cost,weight]

theorem Bound.param (i : Fin 6) : Bound m (wt i) (Mark.param i : Rep K) := by
  intro d hd
  rw [Mark.param,AddMonoidAlgebra.coeff_single] at hd
  have he : d = (Pi.single i 1,0,0) := mem_singleton.mp
    (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hd))
  simp [he,cost,wt_single]

theorem Good.param (i : Fin 6) (hi : i = 0 ∨ i = 1 ∨ i = 5) :
    Good m (wt i) (Mark.param i : Rep K) := by
  apply Good.single
  · simp [cost,wt_single]
  · rcases hi with rfl|rfl|rfl <;> simp [bare]

theorem Good.rho : Good m 0 (Mark.param 5 : Rep K) := Good.param 5 (.inr (.inr rfl))
theorem Good.D : Good m 2 (Mark.param 0 : Rep K) := Good.param 0 (.inl rfl)
theorem Good.e : Good m 2 (Mark.param 1 : Rep K) := Good.param 1 (.inr (.inl rfl))
theorem Bound.V : Bound m 2 (Mark.param 2 : Rep K) := Bound.param 2
theorem Bound.B : Bound m 1 (Mark.param 3 : Rep K) := Bound.param 3
theorem Bound.q : Bound m 1 (Mark.param 4 : Rep K) := Bound.param 4

theorem Good.natCast (n : ℕ) : Good m 0 (n : Rep K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact Good.zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add Good.one

theorem Good.four : Good m 0 (4 : Rep K) := by simpa using (Good.natCast (K:=K) (m:=m) 4)
theorem Good.eight : Good m 0 (8 : Rep K) := by simpa using (Good.natCast (K:=K) (m:=m) 8)

theorem Bound.left (hf : Bound m a f) (hg : Good m 0 g) : Bound m a (f*g) :=
  hf.mul hg.bound (by omega)

theorem Bound.right (hg : Bound m a g) (hf : Good m 0 f) : Bound m a (f*g) :=
  hf.bound.mul hg (by omega)

theorem Good.left (hf : Good m a f) (hg : Good m 0 g) : Good m a (f*g) :=
  hf.mul hg (by omega)

theorem Good.right (hg : Good m a g) (hf : Good m 0 f) : Good m a (f*g) :=
  hf.mul hg (by omega)

theorem Bound.plus (hf : Bound m a f) (hg : Bound m b g) : Bound m (a+b) (f*g) :=
  hf.mul hg le_rfl

theorem Good.plus (hf : Good m a f) (hg : Good m b g) : Good m (a+b) (f*g) :=
  hf.mul hg le_rfl

theorem Bound.strict (hf : Bound m 0 f) (h : m.card = 1 → Bound m 1 f) : Good m 0 f :=
  ⟨hf, fun d hd hm he => by have := h hm d hd; omega⟩

def geo (n : ℕ) (f : Rep K) := ∑ i ∈ range n, f^i

theorem Good.geo (hf : Good m 0 f) (n : ℕ) : Good m 0 (geo n f) :=
  Good.sum _ fun i _ => hf.pow i

/-- A truncation in total degree retains the marked bound for
arbitrary rational coefficients of the logarithm powers. -/
def logSum (n : ℕ) (t : ℕ → K) (f : Rep K) :=
  ∑ j ∈ range n, C (t j) * (f-1)^j

theorem Good.logSum (hf : Good m 0 f) (n : ℕ) (t : ℕ → K) :
    Good m 0 (logSum n t f) :=
  Good.sum _ fun j _ => (Good.C (t j)).prod ((hf.sub Good.one).pow j)

end Turns.Reversal.Straight.Mark
