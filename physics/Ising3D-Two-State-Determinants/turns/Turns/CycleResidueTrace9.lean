import Turns.CycleResidueTrace9Ops

/-!
# Three length-six contractions for the divided cyclic trace

The ordinary walk keeps its full displacement, the two twisted walks only
the signed sum of its coordinates. The same packed recurrence handles all
three by changing the displacement update and the final ray.
-/

namespace Turns.CycleRow.ModNine
open Walk (Ray Site step)
open MvPolynomial (X)

/-- The parameter `n` leaves one step at the end of a length-`n+1` suffix.
The successor match forces evaluation of the packed displacement before
branching into six successors, to share states in kernel reduction. -/
def paths (B w : ℕ) (move : Ray → ℕ → ℕ) (dist : ℕ → ℕ) (o : ℕ) (t : Ray) :
    ℕ → Ray → ℕ → Vector
  | 0, r, p => if move r p = o then first B w r t else 0
  | n+1, r, p =>
    match 1+p with
    | 0 => 0
    | p+1 => if dist (move r p) > n+1 then 0 else
      extend B w r (fun s => paths B w move dist o t n s (move r p))

def lineMove (r : Ray) (p : ℕ) := if r.2 then p - 1 else p + 1

def trace (B w : ℕ) : Slot :=
  let f := paths B w shift pdist origin root 5 root origin 0
  let g := paths B w lineMove (fun _ => 0) 24 (1,true) 5 root 24 0
  let h := paths B w lineMove (fun _ => 0) 24 (2,true) 5 root 24 0
  plus (plus (plus f f) (plus g g)) (plus h h)

private theorem single (B w : ℕ) (r t : Ray) (P : Prop) [Decidable P] :
    Sound B w 0 (if P then first B w r t else 0)
      (∑ s : Ray, prepend X r s (if s = t ∧ P then start else 0)) := by
  by_cases h : P
  · rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · simpa only [h, and_self, ite_true] using first_ok B w r t
    · intro s _ hs
      rw [ite_eq_right (fun hh => hs hh.1), prepend_zero]
  · simp only [h, and_false, ite_false, prepend_zero, Finset.sum_const_zero]
    exact Sound.zero B w 0

private theorem ordinary (B w n : ℕ) (r : Ray) (p : Site) (hp : distance p + n ≤ 23) :
    Sound B w n (paths B w shift pdist origin root n r (pack p))
      (suffix X (n+1) r p) := by
  induction n generalizing r p with
  | zero =>
    have h := (distance_step p r).1
    rw [paths, ← pack_shift p (by omega), suffix]
    simp only [suffix,pack_origin (-step r + p) (by omega)]
    exact single _ _ _ _ _
  | succ n ih =>
    rw [paths, Nat.add_comm 1]
    dsimp only
    have h := (distance_step p r).1
    rw [← pack_shift p (by omega), pack_dist _ (by omega), suffix]
    split
    · rename_i ho
      simp only [suffix_outside X (n+1) _ _ ho, prepend_zero, Finset.sum_const_zero]
      exact Sound.zero _ _ _
    · apply extend_ok
      intro s
      exact ih s _ (by omega)

private theorem projected (B w n : ℕ) (r t : Ray) (p : ℤ) (hp : p.natAbs + n ≤ 23) :
    Sound B w n (paths B w lineMove (fun _ => 0) 24 t n r (p + 24).toNat)
      (lineSuffix X t (n+1) r p) := by
  have hmove (r : Ray) (q : ℤ) (hq : q.natAbs ≤ 23) :
      lineMove r (q + 24).toNat = (-(if r.2 then 1 else -1) + q + 24).toNat := by
    cases h : r.2 <;> simp [lineMove, h] <;> omega
  induction n generalizing r p with
  | zero =>
    have ho : (-(if r.2 then 1 else -1) + p + 24).toNat = 24 ↔
        -(if r.2 then (1 : ℤ) else -1) + p = 0 := by omega
    rw [paths, hmove _ _ (by omega), lineSuffix]
    simp only [lineSuffix, ho]
    exact single _ _ _ _ _
  | succ n ih =>
    rw [paths, Nat.add_comm 1]
    dsimp only
    rw [ite_eq_right (by omega), hmove _ _ (by omega), lineSuffix]
    apply extend_ok
    intro s
    exact ih s _ (by split <;> omega)

theorem Rep.twice {B w j : ℕ} {u : Slot} {p : Poly} (h : Rep B w j u p) :
    Rep B w j (ModNine.plus u u) (2*p) := by
  rw [two_mul]
  exact h.plus h

theorem rep_trace (B w : ℕ) :
    Valid B w 6 (trace B w).1 (trace B w).2
      (rooted X 6 + lineRooted X 6 1 + lineRooted X 6 2) := by
  have go := (ordinary B w 5 root 0 (by decide)).p₀.twice
  have g₁ := (projected B w 5 root (1,true) 0 (by decide)).p₀.twice
  have g₂ := (projected B w 5 root (2,true) 0 (by decide)).p₀.twice
  rw [show pack 0 = origin from rfl] at go
  rw [show ((0:ℤ) + 24).toNat = 24 from rfl] at g₁ g₂
  change Rep B w 6 (trace B w) (rooted X 6 + lineRooted X 6 1 + lineRooted X 6 2)
  unfold trace rooted lineRooted
  exact (go.plus g₁).plus g₂

end Turns.CycleRow.ModNine
