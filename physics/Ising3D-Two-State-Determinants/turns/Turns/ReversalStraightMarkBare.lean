import Turns.ReversalStraightMarkVariables

/-! # Improved Laurent bound at D=e=ρ=0 on a single marked axis -/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open Finset

variable {K : Type*} [CommRing K] {m : Finset (Fin 3)}
variable {a b c : ℤ} {f g : Rep K}

def bareCost (m : Finset (Fin 3)) (d : Deg) : ℤ :=
  (weight d.1 : ℤ) + d.2.1 + 3*∑ i ∈ m, d.2.2 i

def BareBound (m : Finset (Fin 3)) (c : ℤ) (f : Rep K) :=
  ∀ d : Deg, f.coeff d ≠ 0 → bare d.1 → c ≤ bareCost m d

theorem bareCost_add (m : Finset (Fin 3)) (d e : Deg) :
    bareCost m (d+e) = bareCost m d + bareCost m e := by
  simp only [bareCost,Prod.fst_add,Prod.snd_add,Pi.add_apply,wt_add,Nat.cast_add,sum_add_distrib]
  ring

theorem BareBound.upper {d : Exp} {a : ℕ} {z : Fin 3 → ℤ}
    (h : BareBound (marked z) 0 f) (hc : f.coeff (d,a,z) ≠ 0) (hb : bare d) :
    3*negSum z ≤ weight d + a := by
  have hw := h _ hc hb
  simp only [bareCost,sum_marked] at hw
  omega

theorem BareBound.weaken (hf : BareBound m a f) (h : b ≤ a) : BareBound m b f :=
  fun d hd hb => h.trans (hf d hd hb)

theorem BareBound.add (hf : BareBound m a f) (hg : BareBound m a g) : BareBound m a (f+g) :=
  fun d hd => (add_split hd).elim (hf d) (hg d)

theorem BareBound.neg (hf : BareBound m a f) : BareBound m a (-f) :=
  fun d hd => hf d (by simpa using hd)

theorem BareBound.sub (hf : BareBound m a f) (hg : BareBound m a g) : BareBound m a (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem BareBound.mul (hf : BareBound m a f) (hg : BareBound m b g) (h : c ≤ a+b) :
    BareBound m c (f*g) := by
  intro d hd hb
  obtain ⟨i,j,hi,hj,rfl⟩ := mul_split hd
  rw [bareCost_add]
  obtain ⟨hl,hr⟩ := (bare_add i.1 j.1).mp hb
  exact h.trans (add_le_add (hf i hi hl) (hg j hj hr))

theorem BareBound.left (hf : BareBound m a f) (hg : BareBound m 0 g) : BareBound m a (f*g) :=
  hf.mul hg (by omega)

theorem BareBound.right (hg : BareBound m a g) (hf : BareBound m 0 f) : BareBound m a (f*g) :=
  hf.mul hg (by omega)

theorem BareBound.plus (hf : BareBound m a f) (hg : BareBound m b g) : BareBound m (a+b) (f*g) :=
  hf.mul hg le_rfl

theorem BareBound.zero : BareBound m a (0 : Rep K) := by simp [BareBound]

theorem BareBound.single (d : Deg) (x : K) (h : a ≤ bareCost m d) :
    BareBound m a (AddMonoidAlgebra.single d x) := by
  intro e he _
  rw [AddMonoidAlgebra.coeff_single] at he
  have : e = d := mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr he))
  rwa [this]

theorem BareBound.C (x : K) : BareBound m 0 (Mark.C x) := by
  apply BareBound.single
  simp [bareCost,weight]

theorem BareBound.one : BareBound m 0 (1 : Rep K) := BareBound.C 1

theorem BareBound.two : BareBound m 0 (2 : Rep K) := by
  rw [← one_add_one_eq_two]; exact BareBound.one.add BareBound.one

theorem BareBound.pow (hf : BareBound m 0 f) (k : ℕ) : BareBound m 0 (f^k) := by
  induction k with
  | zero => rw [pow_zero]; exact BareBound.one
  | succ k ih => rw [pow_succ]; exact ih.left hf

theorem BareBound.sum {ι : Type*} (s : Finset ι) {p : ι → Rep K}
    (h : ∀ i ∈ s, BareBound m a (p i)) : BareBound m a (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact BareBound.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem BareBound.geo (hf : BareBound m 0 f) (n : ℕ) : BareBound m 0 (geo n f) :=
  BareBound.sum _ fun i _ => hf.pow i

theorem BareBound.logSum (hf : BareBound m 0 f) (n : ℕ) (t : ℕ → K) :
    BareBound m 0 (logSum n t f) :=
  BareBound.sum _ fun j _ => (BareBound.C (t j)).left ((hf.sub BareBound.one).pow j)

def barePrice (m : Finset (Fin 3)) (i : Fin 3) : ℤ := if i ∈ m then 3 else 0

theorem BareBound.L (i : Fin 3) (a : ℤ) :
    BareBound m (a*barePrice m i) (axis i a : Rep K) := by
  apply BareBound.single
  have hs : (∑ j ∈ m, (Pi.single i a : Fin 3 → ℤ) j) = if i ∈ m then a else 0 := by
    simp [Pi.single_apply]
  simp only [bareCost,weight,Pi.zero_apply,mul_zero,sum_const_zero,Nat.cast_zero,zero_add,hs,barePrice]
  split <;> omega

theorem BareBound.L_pos (i : Fin 3) : BareBound m (barePrice m i) (axis i 1 : Rep K) := by
  simpa using (BareBound.L (K:=K) (m:=m) i 1)

theorem BareBound.L_inv (i : Fin 3) : BareBound m (-barePrice m i) (axis i (-1) : Rep K) := by
  simpa using (BareBound.L (K:=K) (m:=m) i (-1))

theorem BareBound.tau : BareBound m 1 (tau : Rep K) := by
  apply BareBound.single
  simp [bareCost,weight]

theorem BareBound.param (i : Fin 6) : BareBound m (wt i) (Mark.param i : Rep K) := by
  apply BareBound.single
  simp [bareCost,wt_single]

theorem BareBound.V : BareBound m 2 (Mark.param 2 : Rep K) := BareBound.param 2
theorem BareBound.B : BareBound m 1 (Mark.param 3 : Rep K) := BareBound.param 3
theorem BareBound.q : BareBound m 1 (Mark.param 4 : Rep K) := BareBound.param 4

/-- Every monomial is removed at the second specialization. -/
def Removed (f : Rep K) := ∀ d : Deg, f.coeff d ≠ 0 → ¬ bare d.1

theorem Removed.param (i : Fin 6) (h : i = 0 ∨ i = 1 ∨ i = 5) :
    Removed (Mark.param i : Rep K) := by
  intro d hd
  rw [Mark.param,AddMonoidAlgebra.coeff_single] at hd
  have he : d = (Pi.single i 1,0,0) := mem_singleton.mp
    (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hd))
  rcases h with rfl|rfl|rfl <;> simp [he,bare]

theorem Removed.D : Removed (Mark.param 0 : Rep K) := Removed.param 0 (.inl rfl)
theorem Removed.e : Removed (Mark.param 1 : Rep K) := Removed.param 1 (.inr (.inl rfl))
theorem Removed.rho : Removed (Mark.param 5 : Rep K) := Removed.param 5 (.inr (.inr rfl))

theorem Removed.bound (hf : Removed f) : BareBound m a f :=
  fun d hd hb => False.elim (hf d hd hb)

theorem Removed.left (hf : Removed f) (g : Rep K) : Removed (f*g) := by
  intro d hd hb
  obtain ⟨i,j,hi,_,rfl⟩ := mul_split hd
  exact hf i hi (((bare_add i.1 j.1).mp hb).1)

theorem Removed.right (hg : Removed g) (f : Rep K) : Removed (f*g) := by
  rw [mul_comm]; exact hg.left f

theorem Removed.neg (hf : Removed f) : Removed (-f) :=
  fun d hd => hf d (by simpa using hd)

theorem Removed.add (hf : Removed f) (hg : Removed g) : Removed (f+g) :=
  fun d hd => (add_split hd).elim (hf d) (hg d)

end Turns.Reversal.Straight.Mark

