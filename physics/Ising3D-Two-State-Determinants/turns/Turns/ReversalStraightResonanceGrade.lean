import Turns.ReversalStraightResonanceCost
import Turns.ReversalStraightMarkVariables

/-!
# The homogeneous product rule at a prescribed lower cost

No cancellation hypothesis is needed. Terms of equal cost are added
in the actual coefficient ring before the resulting identity is used.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open scoped Polynomial
open Finset

variable {K : Type*} [CommRing K] {m : Finset (Fin 3)} {a b c : ℤ}
  {F G : Rep K[X]} {f g : Rep K}

theorem layer_support (m : Finset (Fin 3)) (a : ℤ) (F : Rep K[X]) :
    (layer m a F).coeff.support ⊆ F.coeff.support := by
  intro t ht
  by_contra h
  apply Finsupp.mem_support_iff.mp ht
  simp [layer_coeff,Finsupp.notMem_support_iff.mp h]

theorem layer_add (m : Finset (Fin 3)) (a : ℤ) (F G : Rep K[X]) :
    layer m a (F+G) = layer m a F + layer m a G := by
  ext t
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,layer_coeff,Polynomial.eval_add]
  split <;> simp

theorem layer_sub (m : Finset (Fin 3)) (a : ℤ) (F G : Rep K[X]) :
    layer m a (F-G) = layer m a F - layer m a G := by
  ext t
  simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,layer_coeff,Polynomial.eval_sub]
  split <;> simp

theorem layer_mul (hF : Bound m a F) (hG : Bound m b G) :
    layer m (a+b) (F*G) = layer m a F * layer m b G := by
  ext d
  rw [layer_coeff,AddMonoidAlgebra.coeff_mul,AddMonoidAlgebra.coeff_mul,
    Finsupp.sum_of_support_subset _ (layer_support m a F) _ (by intros; simp)]
  have hstep (i : Deg) (p : K) :
      ((layer m b G).coeff.sum fun j q => if i+j = d then p*q else 0) =
      ∑ j ∈ G.coeff.support, if i+j = d then p*(layer m b G).coeff j else 0 :=
    Finsupp.sum_of_support_subset _ (layer_support m b G) _ (by intros; simp)
  simp only [hstep]
  simp only [Finsupp.sum,Polynomial.eval_finsetSum,Finset.ite_sum_zero]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := hF i (Finsupp.mem_support_iff.mp hi)
  have hj' := hG j (Finsupp.mem_support_iff.mp hj)
  by_cases h : i+j = d
  · subst d
    rw [ite_eq_left rfl,ite_eq_left rfl,Polynomial.eval_mul,cost_add,layer_coeff,layer_coeff]
    split_ifs <;> first | omega | simp
  · simp [h]

structure Lowest (m : Finset (Fin 3)) (a : ℤ) (F : Rep K[X]) (f : Rep K) : Prop where
  bound : Bound m a F
  eq : layer m a F = f

namespace Lowest

theorem add (hf : Lowest m a F f) (hg : Lowest m a G g) : Lowest m a (F+G) (f+g) :=
  ⟨hf.bound.add hg.bound,by rw [layer_add,hf.eq,hg.eq]⟩

theorem sub (hf : Lowest m a F f) (hg : Lowest m a G g) : Lowest m a (F-G) (f-g) :=
  ⟨hf.bound.sub hg.bound,by rw [layer_sub,hf.eq,hg.eq]⟩

theorem mul (hf : Lowest m a F f) (hg : Lowest m b G g) : Lowest m (a+b) (F*G) (f*g) :=
  ⟨hf.bound.plus hg.bound,by rw [layer_mul hf.bound hg.bound,hf.eq,hg.eq]⟩

theorem weaken (hf : Lowest m a F f) (ha : b < a) : Lowest m b F 0 := by
  refine ⟨hf.bound.weaken ha.le,?_⟩
  ext d
  rw [layer_coeff]
  by_cases hd : F.coeff d = 0
  · simp [hd]
  have := hf.bound d hd
  simp [show cost m d ≠ b by omega]

theorem single (d : Deg) (P : K[X]) (h : cost m d = a) :
    Lowest m a (AddMonoidAlgebra.single d P) (AddMonoidAlgebra.single d (P.eval 1)) := by
  constructor
  · intro e he
    rw [AddMonoidAlgebra.coeff_single] at he
    have hh : e = d := mem_singleton.mp
      (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr he))
    rw [hh,h]
  · ext e
    rw [layer_coeff,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single]
    by_cases hh : e = d
    · subst e
      simp [h]
    · simp [Finsupp.single_eq_of_ne hh]

theorem scalar (P : K[X]) : Lowest m 0 (C P) (C (P.eval 1)) :=
  single _ _ (by simp [cost,weight])

theorem one : Lowest m 0 (1 : Rep K[X]) (1 : Rep K) := by
  have := scalar (m:=m) (1 : K[X])
  rw [Polynomial.eval_one] at this
  exact this

theorem zero : Lowest m a (0 : Rep K[X]) (0 : Rep K) := by
  refine ⟨?_,?_⟩
  · simp [Bound]
  · ext t
    simp [layer_coeff]

theorem natCast (n : ℕ) : Lowest m 0 (n : Rep K[X]) (n : Rep K) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using (zero (m:=m) (a:=0) (K:=K))
  | succ n ih => simpa only [Nat.cast_succ] using ih.add one

theorem two : Lowest m 0 (2 : Rep K[X]) (2 : Rep K) := by
  simpa using (natCast (m:=m) (K:=K) 2)

theorem prm (i : Fin 6) :
    Lowest m (wt i) (param i : Rep K[X]) (param i : Rep K) := by
  simpa [param] using single (m:=m) (Pi.single i 1,0,0) (1 : K[X])
    (a:=wt i) (by simp [cost,wt_single])

theorem time : Lowest m 1 (tau : Rep K[X]) (tau : Rep K) := by
  simpa [tau] using single (m:=m) (0,1,0) (1 : K[X]) (a:=1) (by simp [cost,weight])

theorem rail (i : Fin 3) (j : ℤ) :
    Lowest m (j*price m i) (axis i j : Rep K[X]) (axis i j : Rep K) := by
  have hs : (∑ k ∈ m, (Pi.single i j : Fin 3 → ℤ) k) = if i ∈ m then j else 0 :=
    by simp [Pi.single_apply]
  simpa [axis] using single (m:=m) (0,0,Pi.single i j) (1 : K[X]) (a:=j*price m i)
    (by simp only [cost,weight,Pi.zero_apply,mul_zero,sum_const_zero,Nat.cast_zero,
      zero_add,hs,price]; split <;> omega)

theorem pow (hf : Lowest m 0 F f) (n : ℕ) : Lowest m 0 (F^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {P : ι → Rep K[X]} {p : ι → Rep K}
    (h : ∀ i ∈ s, Lowest m a (P i) (p i)) :
    Lowest m a (∑ i ∈ s, P i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem log (hf : Lowest m 0 F f) (n : ℕ) (s : ℕ → K[X]) :
    Lowest m 0 (logSum n s F) (logSum n (fun j => (s j).eval 1) f) :=
  sum _ fun j _ => (scalar (s j)).mul ((hf.sub one).pow j)

end Lowest
end Turns.Reversal.Straight.Mark
