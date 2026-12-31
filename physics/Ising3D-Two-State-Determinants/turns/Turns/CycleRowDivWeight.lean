import Turns.CycleRowDivShift
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weights and closure of twisted segments

Rotation preserves both closure and the transition weight. On the
period-three locus it preserves even the first six factors as a product.
A nontrivial third-turn twist changes the closure condition to one
signed displacement equation.
-/

namespace Turns.CycleRow.Nine
open Walk Function

@[to_additive]
theorem triple_prod {G : Type*} [CommMonoid G] (f : Fin 18 → G) :
    (∏ i, f i) = ∏ j : Fin 6, (f (embed j) * f (embed j+6) * f (embed j+6+6)) := by
  have h₁ : ∀ j : Fin 6, Fin.castAdd 12 j = embed j := by decide
  have h₂ : ∀ j : Fin 6, Fin.natAdd 6 (Fin.castAdd 6 j) = embed j + 6 := by decide
  have h₃ : ∀ j : Fin 6, Fin.natAdd 6 (Fin.natAdd 6 j) = embed j + 6 + 6 := by decide
  rw [Fin.prod_univ_add (a := 6) (b := 12), Fin.prod_univ_add (a := 6) (b := 6)]
  simp only [h₁,h₂,h₃,Finset.prod_mul_distrib, mul_assoc]

theorem closed_rotate (w : Word 18) :
    (∑ i, step (rot w i).1) = 0 ↔ (∑ i, step (w i).1) = 0 := by
  let a := (w 2).1
  have hm : ∀ a i j, step (move a i).1 j =
      if a.2 then step i.1 (j + a.1) else -step i.1 (j + a.1) := by decide +kernel
  have he (j : Fin 3) : (∑ i, step (rot w i).1) j =
      if a.2 then (∑ i, step (w i).1) (j + a.1)
      else -(∑ i, step (w i).1) (j + a.1) := by
    change (∑ i : Fin 18, step (move a (w (i+2))).1) j = _
    simp only [Finset.sum_apply, hm]
    have hh := Equiv.sum_comp (Equiv.addRight (2 : Fin 18))
      (fun i => step (w i).1 (j + a.1))
    split
    · exact hh
    · rw [Finset.sum_neg_distrib]
      exact congrArg Neg.neg hh
  constructor
  · intro h
    funext j
    have hh := he (j-a.1)
    rw [h, sub_add_cancel] at hh
    split at hh <;> simpa using hh.symm
  · intro h
    funext j
    rw [he,h]; simp

theorem closed_repeat (a : Fin 3) (w : Word 6) :
    (∑ i, step (repeatWord a w i).1) = 0 ↔
      (if a = 0 then ∑ i, step (w i).1 = 0
       else ∑ i, (if (w i).1.2 then (1 : ℤ) else -1) = 0) := by
  have ht : ∀ a i j, (step i.1 + step (shift a i).1 + step (shift (2*a) i).1) j =
    if a = 0 then 3 * step i.1 j else if i.1.2 then 1 else -1 := by decide +kernel
  have hf : ∀ i, off (embed i+6) = 1 ∧ cut (embed i+6) = i ∧
      off (embed i+6+6) = 2 ∧ cut (embed i+6+6) = i := by decide
  have hh (i : Fin 6) : repeatWord a w (embed i) = w i := congrFun (first_repeat a w) i
  have h₁ (i : Fin 6) : repeatWord a w (embed i+6) = shift a (w i) := by
    rw [repeatWord,(hf i).1,(hf i).2.1, one_mul]
  have h₂ (i : Fin 6) : repeatWord a w (embed i+6+6) = shift (2*a) (w i) := by
    rw [repeatWord,(hf i).2.2.1,(hf i).2.2.2]
  rw [triple_sum, funext_iff]
  simp only [Finset.sum_apply, hh, h₁, h₂, ht, Pi.zero_apply]
  split
  · simp [← Finset.mul_sum, funext_iff]
  · simp


variable {R : Type*} [CommRing R]

def factor (T : Blocks R) (w : Word 18) (i : Fin 18) :=
  T (w i).1 (w (i+1)).1 (w i).2 (w (i+1)).2

def short (T : Blocks R) (w : Word 18) :=
  if (∑ i, step (w i).1) = 0 then ∏ j : Fin 6, factor T w (embed j) else 0

theorem wt_full (T : Blocks R) (w : Word 18) :
    wtCT T 0 w = if (∑ i, step (w i).1) = 0 then ∏ i, factor T w i else 0 := by
  simp only [wtCT, ite_true]
  split
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [factor, shift_zero]
    split
    · next h => rw [h]
    · rfl
  · rfl

theorem short_repeat (T : Blocks R) (a : Fin 3) (w : Word 6) :
    short T (repeatWord a w) = wtCT T a w := by
  simp only [short, closed_repeat,wtCT]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    have h : repeatWord a w (embed i) = w i := congrFun (first_repeat a w) i
    have hh : ∀ i : Fin 6, cut (embed i+1) = i+1 ∧
        off (embed i+1) = if i+1 = 0 then 1 else 0 := by decide
    rw [factor,h,repeatWord,(hh i).1, (hh i).2]
    split
    · next h => rw [h,one_mul]
    · rw [zero_mul,shift_zero]

variable (A C M N : Mat R)
local notation "U" => rule A C (cyclicTurns M N)

omit [CommRing R] in
theorem factor_turn (w : Word 18) (b i : Fin 18) :
    factor U (turn b w) i = factor U w (i+b) := by
  have he : ∀ a x y, (move a x).1 = (move a y).1 ↔ x.1 = y.1 := by decide +kernel
  have hr : ∀ a x y, rev (move a x).1 = (move a y).1 ↔ rev x.1 = y.1 := by decide +kernel
  have ht : ∀ a x y, (move a y).1.1 = (move a x).1.1 + 1 ↔
      y.1.1 = x.1.1 + 1 := by decide +kernel
  simp only [factor,turn,show i+1+b = i+b+1 by ac_rfl]
  simp only [rule, cyclicTurns, he, hr, ht]
  rfl

theorem wt_rotate (w : Word 18) : wtCT U 0 (rot w) = wtCT U 0 w := by
  simp only [wt_full, closed_rotate]
  simp only [rot, factor_turn]
  split
  · exact Equiv.prod_comp (Equiv.addRight (2 : Fin 18)) (factor U w)
  · rfl


omit [CommRing R] in
private theorem factor_fixed {w : Word 18} {b : Fin 18} (h : turn b w = w) (i : Fin 18) :
    factor U w (i+b) = factor U w i := by rw [← factor_turn, h]

theorem short_rotate {w : Word 18} (h : rot^[3] w = w) : short U (rot w) = short U w := by
  simp only [short, closed_rotate]
  split
  · rw [rot_three] at h
    refine Fintype.prod_equiv (Equiv.addRight 2) _ _ (fun j => ?_)
    change factor U (turn 2 w) (embed j) = factor U w (embed (j+2))
    rw [factor_turn]
    have he : ∀ i, embed i + 2 = embed (i+2) ∨ embed i + 2 = embed (i+2)+6 := by decide
    rcases he j with hf|hf
    · rw [hf]
    · rw [hf, factor_fixed _ _ _ _ h]
  · rfl

theorem wt_cube {w : Word 18} (h : rot^[3] w = w) : wtCT U 0 w = short U w ^ 3 := by
  rw [wt_full, short, triple_prod]
  rw [rot_three] at h
  split
  · simp only [factor_fixed _ _ _ _ h, Finset.prod_mul_distrib]
    ring
  · simp

theorem short_cube {w : Word 18} (h : rot w = w) : ∃ a, short U w = a^3 := by
  unfold short
  split
  · refine ⟨factor U w 0 * factor U w 1, ?_⟩
    have hp := factor_fixed A C M N h
    have hf : (∏ i : Fin 6, factor U w (embed i)) =
        factor U w 0 * (factor U w 1 * (factor U w (0+2) * (factor U w (1+2) *
        (factor U w (0+2+2) * (factor U w (1+2+2) * 1))))) := by
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
      rfl
    rw [hf]
    simp only [hp]
    ring
  · exact ⟨0, by simp⟩

end Turns.CycleRow.Nine
