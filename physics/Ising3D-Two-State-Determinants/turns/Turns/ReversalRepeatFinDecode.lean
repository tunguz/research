import Turns.ReversalRepeatFinTargets
import Turns.ReversalRepeatFinData
import Turns.ReversalFiniteCompare

/-!
# Recovering the six variables from the packed factors

The eight-variable product verifier gives the outer coordinates weight two.
Here we double the homogeneous degrees, allowing an auxiliary variable to
supply the missing powers. Setting both extra variables to one recovers the
original polynomial. The comparison uses the full sparse polynomial table.
-/

noncomputable section
namespace Turns.Reversal.Poles.Secondary
open MvPolynomial

def encode (g d e b m _h z _t c : ℕ) : Conv.Blk :=
  Conv.cell (g+17*d+289*z) (b+33*m+1089*e) c

def fits (g d e b m h z t _c : ℕ) : Bool :=
  g < 17 && d < 17 && z < 17 && b < 33 && m < 33 && e < 16 && h == 0 && t == 0

theorem encode_value {g d e b m h z t c : ℕ} (w : ℕ)
    (hv : fits g d e b m h z t c = true) :
    φ (Conv.ep w (encode g d e b m h z t c)) = Finite.mono g d e b m h z t c := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hg,hd⟩,hz⟩,hb⟩,hm⟩,he⟩,rfl⟩,rfl⟩ := hv
  let k := g + 17*d + 289*z
  let j := b + 33*m + 1089*e
  change φ (Conv.ep w (Conv.cell k j c)) = _
  rw [Conv.cell_value _ _ _ _ (by unfold j; omega), Conv.mono]
  rw [show k%17 = g by unfold k; omega, show k/17%17 = d by unfold k; omega,
    show k/289%17 = z by unfold k; omega, show j%33 = b by unfold j; omega,
    show j/33%33 = m by unfold j; omega, show j/1089 = e by unfold j; omega]
  simp [φ_X,Finite.mono]
  ring

def sparse (xs : List ℕ) : Conv.Input := xs.map (Finite.decode encode)

theorem sparse_value (w : ℕ) (xs : List ℕ) (hs : xs.all (Finite.decode fits) = true) :
    φ (Conv.evaluate w (sparse xs)) = Finite.polynomial xs := by
  induction xs with
  | nil => simp [sparse,Conv.evaluate,Finite.polynomial]
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hs
    change φ (Conv.ep w (Finite.decode encode x) + Conv.evaluate w (sparse xs)) =
      Finite.decode Finite.mono x + Finite.polynomial xs
    rw [map_add, ih hs.2]
    exact congrArg (· + Finite.polynomial xs) (encode_value w hs.1)

def agree : List Conv.Equation → List (List ℕ) → Bool
  | [], [] => true
  | e::es, x::xs => x.all (Finite.decode fits) &&
      Conv.compare e.w [e.a] [sparse x] && agree es xs
  | _, _ => false

theorem agree_value {es : List Conv.Equation} {xs : List (List ℕ)}
    (h : agree es xs = true) :
    es.map (fun e => φ e.left) = xs.map Finite.polynomial := by
  induction es generalizing xs with
  | nil => cases xs <;> simp_all [agree]
  | cons e es ih =>
    cases xs with
    | nil => simp [agree] at h
    | cons x xs =>
      simp only [agree,Bool.and_eq_true] at h
      have he := Conv.compare_sound h.1.2
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at he
      rw [List.map_cons,List.map_cons,ih h.2,Conv.Equation.left,he,sparse_value _ _ h.1.1]

theorem solved {q : ℤ} {R : ℕ → Poly}
    (ht : (rows q).map Finite.polynomial = (orders q).map (generator R q))
    (u : Conv.Equation) {E : List Conv.Equation} (ha : agree E (rows q) = true)
    (hc : ((u::E).map fun e => e.left*e.right).sum = 0) :
    -(φ (u.left * u.right)) ∈ rowIdeal R q := by
  have hg := (agree_value ha).trans ht
  have hv : ∀ n ∈ orders q, Valid q n := by
    unfold orders
    by_cases h : q = 0
    · subst q; simp only [ite_true]
      simp [Valid,active]
    · simp [Valid,active,h]
  have hh : ∀ e ∈ E, φ e.left ∈ rowIdeal R q := by
    intro e he
    have hm : φ e.left ∈ E.map (fun a => φ a.left) := List.mem_map_of_mem he
    rw [hg] at hm
    obtain ⟨n,hn,heq⟩ := List.mem_map.mp hm
    exact Ideal.subset_span (show ∃ i, Valid q i ∧ φ e.left = generator R q i from
      ⟨n, hv n hn,heq.symm⟩)
  rw [List.map_cons,List.sum_cons] at hc
  rw [← map_neg, neg_eq_of_add_eq_zero_right hc]
  clear hc ha hg
  induction E with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,map_add,map_mul]
    exact (rowIdeal R q).add_mem ((rowIdeal R q).mul_mem_right _ (hh e (by simp)))
      (ih fun a h => hh a (List.mem_cons_of_mem _ h))

end Turns.Reversal.Poles.Secondary
