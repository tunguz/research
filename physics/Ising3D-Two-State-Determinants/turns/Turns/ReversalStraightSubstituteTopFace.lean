import Turns.ReversalStraightSubstituteTop
import Turns.ReversalStraightResonanceCost
import Turns.ReversalStraightMarkBare

/-!
# One- and two-axis faces of a marked logarithm

The exact negative support of the phase exponents singles out one
subset of axes. At extremal order only its zero-cost layer remains.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open scoped Polynomial PowerSeries
open Mark Finset

variable {R : Type*} [CommRing R]

def faceValue (d : Exp) (m : Finset (Fin 3)) : Rep R →+ R where
  toFun F := F.coeff.sum fun t x =>
    if t.1 = d ∧ marked t.2.2 = m then x * ∏ i, axisTop R (t.2.2 i) else 0
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    apply Finsupp.sum_add_index' <;> intros <;> split <;> simp [add_mul]

theorem faceValue_apply (d : Exp) (m : Finset (Fin 3)) (F : Rep R) :
    faceValue d m F = ∑ t ∈ F.coeff.support,
      if t.1 = d ∧ marked t.2.2 = m then F.coeff t * ∏ i, axisTop R (t.2.2 i) else 0 := rfl

theorem faceValue_add (d : Exp) (m : Finset (Fin 3)) (F G : Rep R) :
    faceValue d m (F+G) = faceValue d m F + faceValue d m G := map_add _ _ _

theorem faceValue_sub (d : Exp) (m : Finset (Fin 3)) (F G : Rep R) :
    faceValue d m (F-G) = faceValue d m F - faceValue d m G := map_sub _ _ _

theorem faceValue_single (d : Exp) (m : Finset (Fin 3)) (t : Deg) (x : R) :
    faceValue d m (AddMonoidAlgebra.single t x) =
      if t.1 = d ∧ marked t.2.2 = m then x * ∏ i, axisTop R (t.2.2 i) else 0 := by
  change (AddMonoidAlgebra.single t x).coeff.sum (fun t y =>
    if t.1 = d ∧ marked t.2.2 = m then y * ∏ i, axisTop R (t.2.2 i) else 0) = _
  rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]

theorem faceValue_mul_single (d : Exp) (m : Finset (Fin 3)) (F : Rep R) (u : Deg) (x : R) :
    faceValue d m (F * AddMonoidAlgebra.single u x) =
      ∑ t ∈ F.coeff.support, if t.1+u.1 = d ∧ marked (t.2.2+u.2.2) = m then
        F.coeff t * x * ∏ i, axisTop R (t.2.2 i + u.2.2 i) else 0 := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  rw [Finsupp.sum_mul, map_finsuppSum]
  simp only [AddMonoidAlgebra.single_mul_single, faceValue_single]
  rfl

theorem faceValue_mul_single_ray (d : Exp) (m : Finset (Fin 3)) (F : Rep R)
    (hf : ∀ t ∈ F.coeff.support, t.2.2 = 0) (z : Fin 3 → ℤ) (x : R) :
    faceValue d m (F * AddMonoidAlgebra.single (0,0,z) x) =
      if marked z = m then (∑ t ∈ F.coeff.support, if t.1 = d then F.coeff t else 0) *
        x * ∏ i, axisTop R (z i) else 0 := by
  rw [faceValue_mul_single]
  by_cases hz : marked z = m
  · rw [ite_eq_left hz, sum_mul, sum_mul]
    refine sum_congr rfl ?_
    intro t ht
    simp [hf t ht, hz, ite_mul]
  · rw [ite_eq_right hz]
    refine sum_eq_zero ?_
    intro t ht
    simp [hf t ht, hz]

private theorem face_cost (d : Exp) (m : Finset (Fin 3)) (F : Rep R[X]) :
    faceValue d m (cost0 m F) =
      ∑ t ∈ F.coeff.support, if t.1 = d ∧ marked t.2.2 = m ∧ cost m t = 0
      then (F.coeff t).eval 1 * ∏ i, axisTop R (t.2.2 i) else 0 := by
  rw [faceValue_apply]
  have hi : (cost0 m F).coeff.support ⊆ F.coeff.support := by
    intro t ht
    rw [Finsupp.mem_support_iff, cost0_coeff] at ht
    by_contra hn
    rw [Finsupp.notMem_support_iff.mp hn] at ht
    simp at ht
  rw [sum_subset hi]
  · refine sum_congr rfl ?_
    intro t _
    rw [cost0_coeff]
    split_ifs <;> simp_all
  · intro t ht hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul, ite_self]


private theorem selected (d : Exp) (t : Deg) (r : ℕ) (x : R) :
    (∑ m ∈ (univ : Finset (Fin 3)).powersetCard r, if t.1 = d ∧ marked t.2.2 = m ∧ cost m t = 0
      then x else 0) =
    if t.1 = d ∧ (marked t.2.2).card = r ∧ cost (marked t.2.2) t = 0 then x else 0 := by
  by_cases hm : (marked t.2.2).card = r
  · rw [sum_eq_single_of_mem (marked t.2.2) (mem_powersetCard.mpr ⟨subset_univ _,hm⟩)]
    · simp [hm]
    · intro m _ he
      simp [Ne.symm he]
  · simp only [hm, false_and, and_false, ↓reduceIte]
    apply sum_eq_zero
    intro m h
    have hn : marked t.2.2 ≠ m := fun h' => hm (h' ▸ (mem_powersetCard.mp h).2)
    simp [hn]

namespace LogRow
variable {K : Type*} [NormedField K] {d : Exp} {w : K⟦X⟧} (l : LogRow d w) {k r : ℕ}

private theorem top_faces (hk : 0 < k) (hw : weight d = k+r)
    (hm : ∀ t ∈ l.F.coeff.support, t.1 = d →
      k + t.2.1 ≤ ∑ i, AtMost.cost (t.2.2 i) → r ≤ (marked t.2.2).card) :
    l.asLaurent.coeff (-(k:ℤ)) =
      ∑ m ∈ (univ : Finset (Fin 3)).powersetCard r, faceValue d m (cost0 m l.F) := by
  have ha (t : Deg) (ht : t ∈ l.F.coeff.support) (he : t.1 = d) :
      ∑ i, AtMost.cost (t.2.2 i) ≤ k+t.2.1 ∧
      ((∑ i, AtMost.cost (t.2.2 i)) = k+t.2.1 ↔
        (marked t.2.2).card = r ∧ cost (marked t.2.2) t = 0) := by
    have hh := (l.good (marked t.2.2)).bound t (Finsupp.mem_support_iff.mp ht)
    have hc := cost_identity t.2.2
    have h := hm t ht he
    simp only [cost, sum_marked, he, hw] at hh ⊢
    omega
  rw [l.top hk (fun t ht he => (ha t ht he).1)]
  simp only [face_cost]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t ht
  rw [selected]
  by_cases he : t.1 = d
  · simp only [(ha t ht he).2]
  · simp [he]

theorem top_odd (hk : 0 < k) (hw : weight d = k+1) :
    l.asLaurent.coeff (-(k:ℤ)) = ∑ i : Fin 3, faceValue d {i} (cost0 {i} l.F) := by
  rw [l.top_faces hk hw, powersetCard_one, sum_map]
  · rfl
  intro t _ _ hh
  have h := cost_identity t.2.2
  by_contra! he
  have hn : negSum t.2.2 = 0 := by simp [negSum,card_eq_zero.mp (by omega : (marked t.2.2).card = 0)]
  omega

theorem top_even (hk : 2 ≤ k) (hw : weight d = k+2) (hb : bare d)
    (hs : ∀ m : Finset (Fin 3), m.card = 1 → Mark.BareBound m 0 l.F) :
    l.asLaurent.coeff (-(k:ℤ)) = ∑ m ∈ (univ : Finset (Fin 3)).powersetCard 2,
      faceValue d m (cost0 m l.F) := by
  apply l.top_faces (by omega) hw
  rintro ⟨e,a,z⟩ ht he hh
  change e = d at he
  subst e
  change k+a ≤ ∑ i, AtMost.cost (z i) at hh
  change 2 ≤ (marked z).card
  have h := cost_identity z
  by_contra! he
  by_cases hz : (marked z).card = 0
  · have hn : negSum z = 0 := by simp [negSum, card_eq_zero.mp hz]
    omega
  · have hc := (hs (marked z) (by omega)).upper (d:=d) (a:=a) (z:=z)
      (Finsupp.mem_support_iff.mp ht) hb
    omega

end LogRow
end Turns.Reversal.Straight.Infinity
