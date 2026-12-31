import Turns.CycleRowPacked

/-!
# Contracting opposite rays before a cyclic turn

The two signs of either perpendicular axis use the same transition
matrix. Their suffixes can be added before either multiplication.
-/

namespace Turns.CycleRow.Fast
open Walk (Ray rev)
open Residue (Var Poly)

/-- Canonical finite axes limit the number of syntactically different
positions seen by the kernel when expanding the recursion. -/
def forward (r : Ray) : Fin 3 := ![1,2,0] r.1
def backward (r : Ray) : Fin 3 := ![2,0,1] r.1

def ext (B w : ℕ) (cc dd : Slot) (r : Ray) (g : Ray → Vector) : Vector :=
  let pair := fun s => join (g (s,false)) (g (s,true))
  join (join (left dd (a B w) (b B w) 0 (g r))
             (left dd cc (neg cc) 0 (g (rev r))))
       (join (left dd (x B w) (y B w) one (pair (forward r)))
             (left dd (x B w) (y B w) (neg one) (pair (backward r))))

private theorem group_sum {R : Type*} [AddCommMonoid R] (r : Ray) (f : Ray → R) :
    (∑ s : Ray, f s) =
      (f r + f (rev r)) +
      ((f (forward r,false) + f (forward r,true)) +
       (f (backward r,false) + f (backward r,true))) := by
  obtain ⟨i,s⟩ := r
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi i with rfl | rfl | rfl <;> cases s <;> simp [rev, forward, backward] <;> ac_rfl

private theorem advance_add (d a b k : Poly) (f g : Channels Poly) :
    advance d a b k (f + g) = advance d a b k f + advance d a b k g := by
  funext i
  fin_cases i <;> simp [advance] <;> ring

theorem group_prepend (z : Var → Poly) (r : Ray) (F : Ray → Channels Poly) :
    (∑ s : Ray, prepend z r s (F s)) =
      (advance (z .d) (z .a) (z .b) 0 (F r) +
       advance (z .d) (z .c) (-z .c) 0 (F (rev r))) +
      (advance (z .d) (z .x) (z .y) 1 (F (forward r,false) + F (forward r,true)) +
       advance (z .d) (z .x) (z .y) (-1) (F (backward r,false) + F (backward r,true))) := by
  have hrev : ∀ t : Ray, t ≠ rev t := by decide
  have hf : ∀ (t : Ray) (s : Bool), t ≠ (forward t,s) ∧ rev t ≠ (forward t,s) ∧
      forward t = t.1 + 1 := by decide
  have hb' : ∀ (t : Ray) (s : Bool), t ≠ (backward t,s) ∧ rev t ≠ (backward t,s) ∧
      backward t ≠ t.1 + 1 := by decide
  rw [group_sum r]
  simp only [prepend, hrev, (hf r false).1, (hf r true).1, (hf r false).2.1,
    (hf r true).2.1, (hb' r false).1, (hb' r true).1, (hb' r false).2.1,
    (hb' r true).2.1, (hb' r true).2.2, ite_true, ite_false]
  rw [ite_eq_left (hf r true).2.2]
  simp only [advance_add]

theorem ext_ok {B w j : ℕ} {cc dd : Slot} (z : Var → Poly)
    {F : Ray → Channels Poly} {G : Ray → Vector}
    (r : Ray) (ha : Rep B w 1 (a B w) (z .a)) (hb : Rep B w 1 (b B w) (z .b))
    (hx : Rep B w 1 (x B w) (z .x)) (hy : Rep B w 1 (y B w) (z .y))
    (hc : Rep B w 1 cc (z .c)) (hd : Rep B w 2 dd (z .d))
    (h : ∀ s, Sound B w j (G s) (F s)) :
    Sound B w (j+1) (ext B w cc dd r G) (∑ s : Ray, prepend z r s (F s)) := by
  have hs := (h r).left' ha hb (Rep.zero B w 0) hd
  have hr := (h (rev r)).left' hc hc.neg (Rep.zero B w 0) hd
  have pair := fun (s : Fin 3) => (h (s,false)).add (h (s,true))
  have h₁ := (pair (forward r)).left' hx hy (rep_one B w) hd
  have h₂ := (pair (backward r)).left' hx hy (rep_one B w).neg hd
  rw [group_prepend]
  exact (hs.add hr).add (h₁.add h₂)

end Turns.CycleRow.Fast
