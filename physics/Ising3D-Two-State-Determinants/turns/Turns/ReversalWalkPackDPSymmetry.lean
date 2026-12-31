import Turns.ReversalWalkTransfer
import Mathlib.Algebra.Ring.Basic

/-!
# Reduction to one octant in the transverse plane

Fixing the starting direction leaves both transverse reflections and the
interchange of the two transverse axes available. They act on displacement
digits as well as on the incoming direction. The recurrence is pruned to a
closed ball of radius at most thirty, so these actions do not cause a carry
between digits.
-/
namespace Turns.Reversal.Packed.Transverse
open ReversalMixed.Walks

def valid (d : ℕ) := d%64 ≤ 62 ∧ d/64%64 ≤ 62 ∧ d/4096 ≤ 62
def width (d : ℕ) := newDist (d%64) + newDist (d/64%64) + newDist (d/4096)

def reflect (d : ℕ) := d%64 + 64*(62 - d/64%64) + 4096*(d/4096)
def swap (d : ℕ) := d%64 + 64*(d/4096) + 4096*(d/64%64)

def rDir : ℕ → ℕ
 | 2 => 3
 | 3 => 2
 | u => u

def sDir : ℕ → ℕ
 | 0 => 0
 | 1 => 1
 | 2 => 4
 | 3 => 5
 | 4 => 2
 | _ => 3

variable {R : Type*} [CommRing R] (p : Inputs R)

private theorem plus_comm (a b : Vec R) : plus a b = plus b a := by simp [plus,add_comm]

private theorem next_reflect (u : ℕ) (a b c d e f : Vec R) :
    next p (rDir u) a b d c e f = next p u a b c d e f := by
  match u with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [next,rDir,join,plus_comm d c]

private theorem next_swap (u : ℕ) (a b c d e f : Vec R) :
    next p (sDir u) a b e f c d = next p u a b c d e f := by
  match u with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [next,sDir,join,plus_comm (plus e f) (plus c d)]

set_option maxHeartbeats 2000000

private theorem dig (d : ℕ) : d/64/64 = d/4096 := Nat.div_div_eq_div_mul _ _ _
private theorem valid_reflect {d : ℕ} (hd : valid d) : valid (reflect d) := by
  unfold reflect valid at *
  omega

private theorem valid_swap {d : ℕ} (hd : valid d) : valid (swap d) := by
  unfold swap valid at *
  omega

private theorem width_reflect {d : ℕ} (hd : valid d) : width (reflect d) = width d := by
  unfold reflect width newDist valid at *
  omega

private theorem width_swap {d : ℕ} (hd : valid d) : width (swap d) = width d := by
  have ha : swap d%64 = d%64 := by unfold swap valid at *; omega
  have hb : swap d/64%64 = d/4096 := by unfold swap valid at *; omega
  have hc : swap d/4096 = d/64%64 := by unfold swap valid at *; omega
  unfold width
  rw [ha,hb,hc]
  omega

private theorem interior {d : ℕ} (h : width d ≤ 30) :
    valid (d+1) ∧ valid (d-1) ∧ valid (d+64) ∧ valid (d-64) ∧
    valid (d+4096) ∧ valid (d-4096) := by
  unfold width newDist valid at *
  omega

private theorem steps_reflect {d : ℕ} (h : width d ≤ 30) :
    reflect d + 1 = reflect (d + 1) ∧ reflect d - 1 = reflect (d - 1) ∧
    reflect d + 64 = reflect (d - 64) ∧ reflect d - 64 = reflect (d + 64) ∧
    reflect d + 4096 = reflect (d + 4096) ∧ reflect d - 4096 = reflect (d - 4096) := by
  unfold width newDist reflect at *
  omega

private theorem steps_swap {d : ℕ} (h : width d ≤ 30) :
    swap d + 1 = swap (d + 1) ∧ swap d - 1 = swap (d - 1) ∧
    swap d + 64 = swap (d + 4096) ∧ swap d - 64 = swap (d - 4096) ∧
    swap d + 4096 = swap (d + 64) ∧ swap d - 4096 = swap (d - 64) := by
  have q := dig d
  have a := dig (d+1)
  have b := dig (d-1)
  have c := dig (d+64)
  have e := dig (d-64)
  have f := dig (d+4096)
  have g := dig (d-4096)
  unfold width newDist swap at *
  omega


private theorem congrArg₆ {α : Type*} (g : α → α → α → α → α → α → α)
    {a a' b b' c c' d d' e e' f f' : α} (ha : a = a') (hb : b = b')
    (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') :
    g a b c d e f = g a' b' c' d' e' f' := by rw [ha,hb,hc,hd,he,hf]

private theorem suffix_reflect {n d : ℕ} (hn : n ≤ 30) (hd : valid d) (i : ℕ) :
    newSuffix p n (reflect d) (rDir i) = newSuffix p n d i := by
  induction n generalizing d i with
  | zero =>
    have ht : (reflect d == newOrigin) = (d == newOrigin) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      have q := dig d
      unfold reflect valid newOrigin at *
      omega
    rw [newSuffix,newSuffix,ht]
    split
    · exact next_reflect p i one zero zero zero zero zero
    · rfl
  | succ n ih =>
    have hw := width_reflect hd
    unfold width at hw
    rw [newSuffix,newSuffix,hw]
    split
    · rfl
    next hw' =>
      have hi : width d ≤ 30 := Nat.le_trans (Nat.le_of_not_lt hw') hn
      obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := steps_reflect hi
      obtain ⟨a,b,c,z,e,f⟩ := interior hi
      have h {d : ℕ} := @ih d (Nat.le_of_succ_le hn)
      rw [q₁,q₂,q₃,q₄,q₅,q₆]
      refine (congrArg₆ (next p (rDir i)) (h a 0) (h b 1) (h z 3) (h c 2) (h e 4) (h f 5)).trans ?_
      exact next_reflect p i _ _ _ _ _ _

private theorem suffix_swap {n d : ℕ} (hn : n ≤ 30) (hd : valid d) (i : ℕ) :
    newSuffix p n (swap d) (sDir i) = newSuffix p n d i := by
  induction n generalizing d i with
  | zero =>
    have ht : (swap d == newOrigin) = (d == newOrigin) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      have q := dig d
      unfold swap valid newOrigin at *
      omega
    rw [newSuffix,newSuffix,ht]
    split
    · exact next_swap p i one zero zero zero zero zero
    · rfl
  | succ n ih =>
    have hw := width_swap hd
    unfold width at hw
    rw [newSuffix,newSuffix,hw]
    split
    · rfl
    next hw' =>
      have hi : width d ≤ 30 := Nat.le_trans (Nat.le_of_not_lt hw') hn
      obtain ⟨q₁,q₂,q₃,q₄,q₅,q₆⟩ := steps_swap hi
      obtain ⟨a,b,c,z,e,f⟩ := interior hi
      have h {d : ℕ} := @ih d (Nat.le_of_succ_le hn)
      rw [q₁,q₂,q₃,q₄,q₅,q₆]
      refine (congrArg₆ (next p (sDir i)) (h a 0) (h b 1) (h e 4) (h f 5) (h c 2) (h z 3)).trans ?_
      exact next_swap p i _ _ _ _ _ _

def yAbs (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1/64%64 < 31 ∨ (s.1/64%64 = 31 ∧ s.2 = 3) then (reflect s.1, rDir s.2) else s

def zAbs (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1/4096 < 31 ∨ (s.1/4096 = 31 ∧ s.2 = 5) then
    (swap (reflect (swap s.1)), sDir (rDir (sDir s.2)))
  else s

def sort (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1/64%64 < s.1/4096 ∨ (s.1/64%64 = s.1/4096 ∧ 4 ≤ s.2) then (swap s.1, sDir s.2) else s

private theorem yAbs_eq {n : ℕ} (hn : n ≤ 30) (s : ℕ × ℕ) (hd : valid s.1) :
    valid (yAbs s).1 ∧ newSuffix p n (yAbs s).1 (yAbs s).2 = newSuffix p n s.1 s.2 := by
  unfold yAbs
  split
  · exact ⟨valid_reflect hd, suffix_reflect p hn hd _⟩
  · exact ⟨hd, rfl⟩

private theorem zAbs_eq {n : ℕ} (hn : n ≤ 30) (s : ℕ × ℕ) (hd : valid s.1) :
    valid (zAbs s).1 ∧ newSuffix p n (zAbs s).1 (zAbs s).2 = newSuffix p n s.1 s.2 := by
  unfold zAbs
  split
  · have a := valid_swap hd
    have b := valid_reflect a
    exact ⟨valid_swap b,(suffix_swap p hn b _).trans
      ((suffix_reflect p hn a _).trans (suffix_swap p hn hd _))⟩
  · exact ⟨hd, rfl⟩

private theorem sort_eq {n : ℕ} (hn : n ≤ 30) (s : ℕ × ℕ) (hd : valid s.1) :
    newSuffix p n (sort s).1 (sort s).2 = newSuffix p n s.1 s.2 := by
  unfold sort
  split
  · exact suffix_swap p hn hd _
  · rfl

def canonical (n d u : ℕ) : ℕ × ℕ :=
  if n ≤ 30 ∧ d%64 ≤ 62 ∧ d/64%64 ≤ 62 ∧ d/4096 ≤ 62 then
    sort (zAbs (yAbs (d,u)))
  else (d,u)

theorem canonical_eq (n d u : ℕ) :
    newSuffix p n (canonical n d u).1 (canonical n d u).2 = newSuffix p n d u := by
  unfold canonical
  split
  next h =>
    obtain ⟨hy,h1⟩ := yAbs_eq p h.1 (d,u) h.2
    obtain ⟨hz,h2⟩ := zAbs_eq p h.1 _ hy
    exact (sort_eq p h.1 _ hz).trans (h2.trans h1)
  · rfl

end Turns.Reversal.Packed.Transverse
