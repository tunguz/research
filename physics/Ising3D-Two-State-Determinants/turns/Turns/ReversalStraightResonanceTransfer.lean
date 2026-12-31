import Turns.ReversalStraightResonanceRead
import Turns.ReversalStraightResonanceFrozen
import Turns.ReversalStraightSubstituteEnd

/-!
# Transfer from individual marked Laurent coefficients to the principal rows

The two equality conditions below only compare polynomials at x = 1.
The support and derivative arguments justify discarding the lower powers
before these evaluations.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open Finset Infinity
open scoped Polynomial

section Transport
variable {R : Type*} [CommRing R] {d : Exp} {m : Finset (Fin 3)} {F G : Rep R[X]}

theorem face_congr
    (h : ∀ t : Deg, t.1 = d → marked t.2.2 = m →
      (F.coeff t).eval 1 = (G.coeff t).eval 1) :
    faceValue d m (cost0 m F) = faceValue d m (cost0 m G) := by
  rw [← sub_eq_zero,← map_sub,faceValue_apply]
  refine sum_eq_zero fun t _ => ?_
  split
  next ht =>
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,cost0_coeff,cost0_coeff,h t ht.1 ht.2,
      sub_self,zero_mul]
  next => rfl

end Transport

section Contract
variable {K : Type*} [NormedField K] (x : Point K)

theorem contract_eq (s : Bool) (w : ℕ) (m : Finset (Fin 3)) (F : Rep K[X]) :
    contract x s w m F = ∑ d ∈ slice s w, mono x d * faceValue d m (cost0 m F) := rfl

theorem contract_congr {s : Bool} {w : ℕ} {m : Finset (Fin 3)} {F G : Rep K[X]}
    (h : ∀ t : Deg, Admissible s t.1 → marked t.2.2 = m → F.coeff t = G.coeff t) :
    contract x s w m F = contract x s w m G := by
  rw [contract_eq,contract_eq]
  refine sum_congr rfl fun d hd => congrArg (mono x d * ·) (face_congr ?_)
  intro t ht hm
  rw [h t (ht.symm ▸ (show Admissible s d from (mem_slice.mp hd).2)) hm]

end Contract

section Transfer
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {Q : ℚ} {y : K} {v : Point K} {P : Exp → ℕ → K} {a : Infinity.Input v P Q y}
    (x : Point K) (l : Infinity.LogRows a) {N : ℕ}

def Matches (l : Infinity.LogRows a) (N : ℕ) : Prop :=
  ∀ d : Exp, weight d ≤ 12 → d 5 = 0 → ∀ t : Deg, t.1 = d →
    ((l d).F.coeff t).eval 1 = ((fullRow K N).coeff t).eval 1

def Clean (l : Infinity.LogRows a) : Prop :=
  ∀ d (m : Finset (Fin 3)), m.card = 1 → BareBound m 0 (l d).F

omit [IsUltrametricDist K] [CharZero K] in
theorem transfer_odd (he : Matches l N) {n : ℕ} (hn : 0 < n) (hw : 2*n ≤ 12) :
    initial x l.principal false (2*n-1) (2*n) =
      ∑ i : Fin 3, contract x false (2*n) {i} (fullRow K N) := by
  simp only [initial,contract_eq]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hw',h₅,_⟩ := mem_slice.mp hd
  rw [LogRows.principal,(l d).top_odd (by omega) (by omega),mul_sum]
  refine sum_congr rfl fun i _ => congrArg (mono x d * ·) (face_congr ?_)
  exact fun t ht _ => he d (by omega) h₅ t ht

omit [IsUltrametricDist K] [CharZero K] in
theorem transfer_even (he : Matches l N) (hb : Clean l) {n : ℕ} (hn : 2 ≤ n) (hw : 2*n ≤ 12) :
    initial x l.principal true (2*n-2) (2*n) =
      ∑ m ∈ (univ : Finset (Fin 3)).powersetCard 2,
        contract x true (2*n) m (fullRow K N) := by
  simp only [initial,contract_eq]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hw',h₅,hb'⟩ := mem_slice.mp hd
  rw [LogRows.principal,(l d).top_even (by omega) (by omega) (hb' rfl) (hb d),mul_sum]
  refine sum_congr rfl fun i _ => congrArg (mono x d * ·) (face_congr ?_)
  exact fun t ht _ => he d (by omega) h₅ t ht

end Transfer
end Turns.Reversal.Straight.Mark.Frozen
