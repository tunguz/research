import Turns.ReversalSharedRadix
import Turns.ReversalSharedCoords

/-!
# Signed packing bounds from the rooted walk

The straight, reversal and turn blocks have just one monomial per
nonzero entry after the shift i = j + 2br. A step from state a to c
has degree at most 1+a-c. Summing along the walk leaves only the two
endpoint states in this bound. At length n each entry has coefficient
mass at most 24^n including all choices of rays and states.
-/

noncomputable section
namespace Turns.Reversal.Shared.Packing
open Walk Matrix

variable {R : Type*} [CommRing R] {x r b j : R}

private theorem signed_sum {ι : Type*} (s : Finset ι) {d M : ℤ}
    (p : ι → ℤ) (u : ι → R) (h : ∀ i, Good x r b j d M (p i) (u i)) :
    Good x r b j d ((s.card:ℤ) * M) (∑ i ∈ s, p i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_empty]
             exact .zero _ _ le_rfl
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul,
      add_comm (_ * M), Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

private def blocks (x r b j : R) : Blocks R :=
  rule (stdA 1 x r) (stdC r) (fun _ _ => stdB r b (j + 2*b*r))

private theorem stdB_shift (r b j : R) : stdB r b (j + 2*b*r) =
      !![0,0;-j,b] := by
    rw [stdB, show 2*r*b - (j + 2*b*r) = -j by ring]

private theorem good_step (x r b j : R) (s t : State) :
    Good x r b j (1 + (s.2.val:ℤ) - t.2.val) 2
      (blocks base (base^37) (base^1369) (base^50653) s.1 t.1 s.2 t.2)
      (blocks x r b j s.1 t.1 s.2 t.2) := by
  have one : Good x r b j 0 2 1 1 := by
    simpa [code] using
      (Good.mono (x:=x) (r:=r) (b:=b) (j:=j) (d:=0) (C:=2) 0 0 0 0 1
        (by decide) (by decide) (by decide) (by decide) (by decide))
  have go (a e k l : ℕ) (z : ℤ) {d : ℤ} (ha : a ≤ d := by decide)
      (he : e ≤ d := by decide) (hk : k ≤ d := by decide)
      (hl : 2*(l:ℤ) ≤ d := by decide) (hz : |z| ≤ 2 := by decide) :=
    Good.mono (x:=x) (r:=r) (b:=b) (j:=j) a e k l z ha he hk hl hz
  have gx : Good x r b j 1 2 base x := by
    simpa [code] using go 1 0 0 0 1 (d:=1)
  have gr : Good x r b j 1 2 (2*base^37) (2*r) := by
    simpa [code] using go 0 1 0 0 2 (d:=1)
  have gr2 : Good x r b j 2 2 (2*(base^37)^2) (2*r^2) := by
    rw [← pow_mul]
    simpa [code] using go 0 2 0 0 2 (d:=2)
  have gb : Good x r b j 1 2 (base^1369) b := by
    simpa [code] using go 0 0 1 0 1 (d:=1)
  have gj : Good x r b j 2 2 (base^50653) j := by
    simpa [code] using go 0 0 0 1 1 (d:=2)
  obtain ⟨s,a⟩ := s
  obtain ⟨t,c⟩ := t
  simp only [blocks, rule, stdB_shift]
  generalize base ^ 50653 = J at gj ⊢
  split_ifs <;> fin_cases a <;> fin_cases c
  · exact one.weaken (by decide) le_rfl
  · exact one
  · exact gr2
  · exact gx
  · exact .zero _ _ (by decide)
  · exact one.neg
  · exact gr2
  · exact gr
  · exact .zero _ _ (by decide)
  · exact .zero _ _ (by decide)
  · exact gj.neg
  · exact gb

private theorem good_walk (x r b j : R) (n : ℕ) (s t : State) (d : Site) :
    Good x r b j ((n:ℤ) + s.2.val - t.2.val) (24^n)
      (walks (blocks base (base^37) (base^1369) (base^50653)) n s t d)
      (walks (blocks x r b j) n s t d) := by
  induction n generalizing s d with
  | zero =>
    rw [walks, walks]
    split
    next h =>
      rw [h.1, Nat.cast_zero, zero_add, sub_self, pow_zero]
      simpa [code] using
        (Good.mono (x:=x) (r:=r) (b:=b) (j:=j) (d:=0) (C:=1) 0 0 0 0 1
          (by decide) (by decide) (by decide) (by decide) (by decide))
    next => exact .zero _ _ (by simp)
  | succ n ih =>
    rw [walks, walks]
    have hcard : (Finset.univ : Finset State).card = 12 := by decide
    rw [show (24:ℤ)^(n+1) = ((Finset.univ : Finset State).card:ℤ) * (2*24^n)
      by rw [hcard]; push_cast; ring]
    apply signed_sum
    intro w
    exact ((good_step x r b j s w).mul (ih w _)).weaken (by omega) le_rfl

theorem good_exact (x r b j : R) (n : ℕ) :
    Good x r b j (n:ℤ) (24^n+24^n)
      (val 1 base (base^37) (base^1369) (base^50653+2*base^1369*base^37) n)
      (val 1 x r b (j+2*b*r) n) := by
  have he (i : Fin 2) := good_walk x r b j n (start,i) (start,i) 0
  simp only [add_sub_cancel_right] at he
  rw [val, val, ← std_coords, ← std_coords, ← rooted_eq, ← rooted_eq, trace_fin_two, trace_fin_two]
  exact ((he 0).add (he 1))

theorem good_val (x r b j : R) (k : ℕ) (hk : k ≤ 16) :
    Good x r b j 36 (2^188)
      (val 1 base (base^37) (base^1369) (base^50653+2*base^1369*base^37) (2*k+4))
      (val 1 x r b (j+2*b*r) (2*k+4)) := by
  have hn : 2*k+4 ≤ 36 := by omega
  have he (i : Fin 2) := good_walk x r b j (2*k+4) (start,i) (start,i) 0
  simp only [add_sub_cancel_right] at he
  have hb : (24:ℤ)^(2*k+4) ≤ 24^36 := pow_le_pow_right₀ (by decide) hn
  rw [val, val, ← std_coords, ← std_coords, ← rooted_eq, ← rooted_eq, trace_fin_two, trace_fin_two]
  exact ((he 0).add (he 1)).weaken (by omega) (by omega)

end Turns.Reversal.Shared.Packing
