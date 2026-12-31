import Turns.ReversalSharedUbPoly

/-!
# Jets for the shared-eigenvalue chart when both coordinates are units

After the changes of variables in ReversalSharedUnitNormal we translate
E and Y by integers. At the final weight test the prime 3 has positive
weight of its own. A divisibility check enforces the required norm bound
on every coefficient of the difference with the proposed initial form.
-/
noncomputable section
namespace Turns.Reversal.Shared.Ux.Jet
open Ub (Poly eval_cons eval_append collect eval_collect)
open IsUltrametricDist

variable {K : Type*} [NormedField K]

def moveE (a : ℤ) (m : Mon) (j : ℕ) : Mon :=
  {m with c := m.c * a^(m.e-j) * m.e.choose j, e := j}
def transE (a : ℤ) (m : Mon) := (List.range (m.e+1)).map (moveE a m)

def moveY (b : ℤ) (m : Mon) (j : ℕ) : Mon :=
  {m with c := m.c * b^(m.y-j) * m.y.choose j, y := j}
def transY (b : ℤ) (m : Mon) := (List.range (m.y+1)).map (moveY b m)

lemma eval_transE (x : X K) (a : ℤ) (m : Mon) :
    eval x (transE a m) = m.eval {x with e := x.e + a} := by
  unfold eval transE
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Mon.eval, Mon.bare, add_pow, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [moveE]
  ring

lemma eval_transY (x : X K) (b : ℤ) (m : Mon) :
    eval x (transY b m) = m.eval {x with y := x.y + b} := by
  unfold eval transY
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Mon.eval, Mon.bare, add_pow, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [moveY]
  ring

def translated (a b : ℤ) (p : Poly) := (p.flatMap (transE a)).flatMap (transY b)
def centered (a b : ℤ) (x : X K) : X K := {x with e := x.e - a, y := x.y - b}

lemma eval_flat (x y : X K) (f : Mon → Poly) (h : ∀ m, eval x (f m) = m.eval y) (p : Poly) :
    eval x (p.flatMap f) = eval y p := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    rw [List.flatMap_cons, eval_append, h, ih, eval_cons]

lemma eval_translated (x : X K) (a b : ℤ) (p : Poly) :
    eval (centered a b x) (translated a b p) = eval x p := by
  rw [translated, eval_flat _ _ _ (fun m => eval_transY _ b m),
    eval_flat _ _ _ (fun m => eval_transE _ a m)]
  simp [centered]

def pre : Weight := ⟨⟨4,false⟩,⟨0,false⟩,⟨2,false⟩,⟨3,false⟩,⟨0,false⟩,⟨4,false⟩⟩
def post : Weight := ⟨⟨10,false⟩,⟨6,false⟩,⟨2,false⟩,⟨3,false⟩,⟨6,false⟩,⟨4,false⟩⟩

def enough (d p : ℕ) (m : Mon) : Bool :=
  let k := (d+p-(m.grade post).degree) / p
  decide (d < (m.grade post).degree + p*k) && decide (m.c % (3:ℤ)^k = 0)

variable [IsUltrametricDist K] {s : ℝ} {x : X K} {p : ℕ}
lemma enough_small (hs : 0 < s) (hs1 : s < 1) (hp : ‖(3:K)‖ ≤ s^p)
    (hg : Good s x post) (d : ℕ) (m : Mon) (he : enough d p m = true) :
    ‖m.eval x‖ < s^d := by
  let k := (d+p-(m.grade post).degree)/p
  obtain ⟨hdeg,hdiv⟩ := Bool.and_eq_true_iff.mp he
  have hd : d < (m.grade post).degree + p*k := of_decide_eq_true hdeg
  obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero (of_decide_eq_true hdiv : m.c % (3:ℤ)^k = 0)
  have hc : ‖(m.c:K)‖ ≤ s^(p*k) := by
    rw [hq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, norm_pow, pow_mul]
    exact (mul_le_of_le_one_right (by positivity) (norm_intCast_le_one K _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hp _)
  rw [Mon.eval, mul_comm, norm_mul]
  apply lt_of_le_of_lt _ (pow_lt_pow_right_of_lt_one₀ hs hs1 hd)
  rw [pow_add]
  exact mul_le_mul (Mon.has hs hg m).le hc (norm_nonneg _) (pow_nonneg hs.le _)

lemma all_small (hs : 0 < s) (hs1 : s < 1) (hp : ‖(3:K)‖ ≤ s^p)
    (hg : Good s x post) (d : ℕ) (l : Poly) (he : l.all (enough d p) = true) :
    ‖eval x l‖ < s^d := by
  induction l with
  | nil => simpa [eval] using pow_pos hs d
  | cons m l ih =>
    rw [List.all_cons] at he
    obtain ⟨hm,hl⟩ := Bool.and_eq_true_iff.mp he
    rw [eval_cons]
    exact add_lt (enough_small hs hs1 hp hg d m hm) (ih hl)

def difference (a b : ℤ) (d : ℕ) (l q : Poly) : Poly :=
  collect (translated a b (l.filterMap (Mon.keep pre d)) ++ Ub.scale (-1) 0 q)

theorem initial (hs : 0 < s) (hs1 : s < 1) (h₃ : ‖(3:K)‖ < 1) (hp : ‖(3:K)‖ ≤ s^p)
    (hg : Good s x pre) {a b : ℤ} (hg' : Good s (centered a b x) post)
    {d : ℕ} {l q : Poly} (he : (difference a b d l q).all (enough d p) = true)
    (h : eval x l = 0) : ‖eval (centered a b x) q‖ < s^d := by
  have hsmall := all_small hs hs1 hp hg' d _ he
  rw [difference, eval_collect, eval_append, Ub.eval_scale, eval_translated, Int.cast_neg,
    Int.cast_one, pow_zero, mul_one, neg_one_mul, ← sub_eq_add_neg] at hsmall
  have hcut := discard hs hs1 h₃ hg d l
  rw [h, zero_sub, norm_neg] at hcut
  simpa only [sub_sub_cancel] using sub_lt hcut hsmall

end Turns.Reversal.Shared.Ux.Jet
