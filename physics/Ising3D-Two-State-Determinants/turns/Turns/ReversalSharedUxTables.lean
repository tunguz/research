import Turns.ReversalSharedUxVal
import Turns.ReversalSharedUxNonunit
import Turns.ReversalSharedTable

/-!
# Agreement with the single homogeneous shared-eigenvalue table

At D = 1 each ux row is converted to the coordinate j = i − 2Eθr by
binomial expansion. The equality with the homogenized row is checked as
a four-variable integer identity, with no nonzero hypotheses.
-/
noncomputable section
namespace Turns.Reversal.Shared.Ux
variable {K : Type*} [NormedField K]

def Mon.branch (m : Mon) (k : ℕ) : Mon :=
  let a := 2*m.y+k
  ⟨m.c * 2^k * m.i.choose k, m.e+a, m.t+a, m.r+k, 0, m.i-k⟩

def Mon.branches (m : Mon) := (List.range (m.i+1)).map m.branch

def Mon.remove (k : ℕ) (m : Mon) : Mon :=
  ⟨-m.c, edeg k m, m.t, m.r, 0, m.i⟩

def shiftEntry (x : X K) := entry x.e x.t x.r (2*x.e*x.t*x.r+x.i)

lemma eval_branches (x : X K) (m : Mon) :
    eval x m.branches = m.eval (shiftEntry x) := by
  unfold eval Mon.branches
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Mon.eval, Mon.bare, shiftEntry, entry, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Mon.branch, pow_add, mul_pow, pow_mul]
  ring

lemma eval_shiftEntry (x : X K) (p : List Mon) :
    eval x (p.flatMap Mon.branches) = eval (shiftEntry x) p := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    rw [List.flatMap_cons, eval_append, eval_branches, ih]
    simp [eval]

def shifted (E θ r i : K) : X K := ⟨E,θ,r,0,i-2*E*θ*r⟩

lemma eval_remove (E θ r i : K) (k : ℕ) (p : List Mon) :
    eval (shifted E θ r i) (p.map (Mon.remove k)) =
      -(p.map (term θ 1 E r i k)).sum := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    rw [List.map_cons, Ub.eval_cons, ih]
    simp [Mon.eval, Mon.bare, Mon.remove, shifted, term]
    ring

def same (k : ℕ) (p : List Mon) : Bool :=
  Sparse.zero ((p.flatMap Mon.branches ++ (Ub.raw k).map (Mon.remove k)).map Mon.sparse)

lemma homEval_one [CharZero K] (E θ r i : K) (k : ℕ) (p : List Mon) (h : same k p = true) :
    homEval θ 1 E r i k = eval (entry E θ r i) p := by
  have hp : shiftEntry (shifted E θ r i) = entry E θ r i := by
    simp [shiftEntry, shifted]
  have v := eval_zero _ (shifted E θ r i) h
  rw [eval_append, eval_shiftEntry, hp, eval_remove, ← sub_eq_add_neg] at v
  exact (sub_eq_zero.mp v).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem all_rows : rows.all (fun s => decide (s.1 ≤ 7) && same s.1 s.2) = true := by
  decide +kernel

theorem of_tables [CharZero K] (h : Shared.Tables K) : Table K := by
  intro E θ r i ht k p hkp
  have hm := List.all_eq_true.mp all_rows (k,p) hkp
  obtain ⟨hk,hp⟩ := Bool.and_eq_true_iff.mp hm
  exact (h θ 1 E r i ht k (of_decide_eq_true hk)).trans (homEval_one E θ r i k p hp)

/-- All pre-shift checks and the nonunit-E branch. The unit branch is
proved separately using the same six shifted rows. -/
theorem raw_excluded_with_unit [CharZero K] [IsUltrametricDist K]
    (h₃ : ‖(3:K)‖ < 1) (E θ r i y : K) (he : ‖E‖ ≤ 1)
    (ht : 0 < ‖θ‖) (ht1 : ‖θ‖ < 1) (hr : ‖r‖ < 1) (hi : ‖i‖ < 1)
    (h : Raw E θ r i y)
    (unit_case : ∀ {x : X K}, Small x → ‖x.e‖ = 1 → ShortScaled x → False) : False :=
  raw_excluded_of_cases h₃ E θ r i y he ht ht1 hr hi h unit_case (nonunit_conflict h₃)

end Turns.Reversal.Shared.Ux
