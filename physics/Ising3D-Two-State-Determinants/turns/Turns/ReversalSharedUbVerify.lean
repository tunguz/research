import Turns.ReversalSharedUbInputs

/-!
# Finite tropical infeasibility certificates

At a branch we take the sign of an integral linear form. A leaf proves
one term in one row strictly smaller than every other term. The witness
for each difference is an unsigned multiple equal to a positive linear
combination of strict inequalities plus a signed combination of equations.
-/

namespace Turns.Reversal.Ub.Trop

def Lin.zero : Lin := ⟨0,0,0,0,0,0,0⟩
def Lin.first : Lin := ⟨1,0,0,0,0,0,0⟩

def Lin.add (u v : Lin) : Lin :=
  ⟨u.d+v.d,u.t+v.t,u.r+v.r,u.j+v.j,u.g+v.g,u.f+v.f,u.y+v.y⟩

def Lin.scale (c : ℤ) (u : Lin) : Lin :=
  ⟨c*u.d,c*u.t,c*u.r,c*u.j,c*u.g,c*u.f,c*u.y⟩

def Lin.neg (u : Lin) : Lin := u.scale (-1)

def Lin.diff (u v : Lin) : Lin := u.add v.neg

theorem Lin.eval_zero (p : Pt) : zero.eval p = 0 := by simp [zero,eval]
theorem Lin.eval_first (p : Pt) : first.eval p = p.d := by simp [first,eval]
theorem Lin.eval_add (u v : Lin) (p : Pt) :
    (u.add v).eval p = u.eval p + v.eval p := by
  simp only [add,eval,Int.cast_add]
  ring

theorem Lin.eval_scale (c : ℤ) (u : Lin) (p : Pt) :
    (u.scale c).eval p = c * u.eval p := by
  simp only [scale,eval,Int.cast_mul]
  ring

theorem Lin.eval_neg (u : Lin) (p : Pt) : u.neg.eval p = -u.eval p := by
  simp [neg,eval_scale]

theorem Lin.eval_diff (u v : Lin) (p : Pt) :
    (u.diff v).eval p = u.eval p - v.eval p := by
  rw [diff,eval_add,eval_neg,sub_eq_add_neg]

def Positive (p : Pt) (a : List Lin) : Prop := ∀ v ∈ a, 0 < v.eval p
def Vanish (p : Pt) (e : List Lin) : Prop := ∀ v ∈ e, v.eval p = 0

def entry (l : List Lin) (i : ℕ) (fallback : Lin) := l[i]?.getD fallback

/-- Little-endian 16-bit entries. Five bits give the row in the context,
and eleven give an integer coefficient before adding a fixed offset. -/
def combination (l : List Lin) (base : Lin) (offset : ℤ) : ℕ → ℕ → Lin
  | 0, _ => Lin.zero
  | k+1, bits =>
    let c := (↑((bits >>> 5) % 2048) : ℤ) + offset
    ((entry l (bits % 32) base).scale c).add (combination l base offset k (bits >>> 16))

variable {p : Pt} {a e : List Lin}

private theorem positive_entry (hp : Pos p) (ha : Positive p a) (i : ℕ) :
    0 < (entry a i Lin.first).eval p := by
  rw [entry]
  cases h : a[i]? with
  | none => simpa only [Option.getD_none,Lin.eval_first] using hp.1
  | some v => exact ha v (List.mem_of_getElem? h)

private theorem vanish_entry (he : Vanish p e) (i : ℕ) :
    (entry e i Lin.zero).eval p = 0 := by
  rw [entry]
  cases h : e[i]? with
  | none => exact Lin.eval_zero p
  | some v => exact he v (List.mem_of_getElem? h)

private theorem coefficient_pos (n : ℕ) : (0:ℝ) < ((n:ℤ)+1:ℤ) := by
  push_cast
  positivity

private theorem positive_combination (hp : Pos p) (ha : Positive p a) (k bits : ℕ) :
    0 < (combination a Lin.first 1 (k+1) bits).eval p := by
  induction k generalizing bits with
  | zero =>
    rw [combination,Lin.eval_add,combination,Lin.eval_zero,add_zero,Lin.eval_scale]
    exact mul_pos (coefficient_pos _) (positive_entry hp ha _)
  | succ k ih =>
    rw [combination,Lin.eval_add,Lin.eval_scale]
    exact add_pos (mul_pos (coefficient_pos _) (positive_entry hp ha _)) (ih _)

private theorem vanish_combination (he : Vanish p e) (k bits : ℕ) :
    (combination e Lin.zero (-1024) k bits).eval p = 0 := by
  induction k generalizing bits with
  | zero => exact Lin.eval_zero p
  | succ k ih =>
    rw [combination,Lin.eval_add,Lin.eval_scale,vanish_entry he,ih,mul_zero,zero_add]

/-- A 128-bit record contains the scale (10 bits), positive count minus one
(3 bits), equation count (3 bits), and up to seven 16-bit entries. -/
def witness (a e : List Lin) (v : Lin) (bits : ℕ) : Bool :=
  let scale := bits % 1024
  let n := (bits >>> 10) % 8 + 1
  let m := (bits >>> 13) % 8
  let good := combination a Lin.first 1 n (bits >>> 16)
  let null := combination e Lin.zero (-1024) m (bits >>> (16 + 16*n))
  decide (v.scale scale = good.add null)

theorem witness_pos (hp : Pos p) (ha : Positive p a) (he : Vanish p e)
    (v : Lin) (bits : ℕ) (h : witness a e v bits = true) : 0 < v.eval p := by
  have h' := congrArg (fun u => Lin.eval u p) (of_decide_eq_true h)
  rw [Lin.eval_scale,Lin.eval_add,vanish_combination he,add_zero] at h'
  have hmul := (positive_combination hp ha _ _).trans_eq h'.symm
  exact pos_of_mul_pos_right hmul (by positivity)

/-- One record per entry, including a dummy record at the chosen index. -/
def least (a e : List Lin) (m : Lin) : List Lin → ℕ → Bool
  | [], _ => true
  | n :: ns, bits =>
    (decide (m = n) || witness a e (n.diff m) (bits % 340282366920938463463374607431768211456)) &&
      least a e m ns (bits >>> 128)

theorem strict_least (hp : Pos p) (ha : Positive p a) (he : Vanish p e)
    (m : Lin) (l : List Lin) (bits : ℕ) (h : least a e m l bits = true) :
    ∀ n ∈ l, n ≠ m → m.eval p < n.eval p := by
  induction l generalizing bits with
  | nil => simp
  | cons n l ih =>
    rw [least,Bool.and_eq_true] at h
    intro u hu hne
    rcases List.mem_cons.mp hu with rfl | hu
    · have hh := witness_pos hp ha he _ _
        ((Bool.or_eq_true_iff.mp h.1).resolve_left (by simp [Ne.symm hne]))
      rw [Lin.eval_diff] at hh
      exact sub_pos.mp hh
    · exact ih _ h.2 u hu hne

def stop (l : List (List Lin)) (a e : List Lin) (k i bits : ℕ) : Bool :=
  match l[k]? with
  | none => false
  | some row => match row[i]? with
    | none => false
    | some m => least a e m row bits

inductive Proof where
  | leaf (k i bits : ℕ)
  | split (q : Lin) (pos neg zero : Proof)

noncomputable def verify (l : List (List Lin)) : Proof → List Lin → List Lin → Bool :=
  Proof.rec (fun k i bits a e => stop l a e k i bits)
    (fun q _ _ _ pos neg zero a e =>
      pos (q::a) e && neg (q.neg::a) e && zero a (q::e))

theorem sound {l : List (List Lin)} (hp : Pos p) (hbal : ∀ row ∈ l, Balanced p row)
    (pr : Proof) (ha : Positive p a) (he : Vanish p e) (h : verify l pr a e = true) :
    False := by
  induction pr generalizing a e with
  | leaf k i bits =>
    change stop l a e k i bits = true at h
    rw [stop] at h
    cases hk : l[k]? with
    | none => simp [hk] at h
    | some row =>
      rw [hk] at h
      cases hi : row[i]? with
      | none => simp [hi] at h
      | some m =>
        obtain ⟨n,hn,hne,hle⟩ := hbal row (List.mem_of_getElem? hk) m (List.mem_of_getElem? hi)
        have hs : least a e m row bits = true := by simpa only [hi] using h
        exact hle.not_gt (strict_least hp ha he m row bits hs n hn hne)
  | split q pos neg zero ip ineg iz =>
    change (verify l pos (q::a) e && verify l neg (q.neg::a) e &&
      verify l zero a (q::e)) = true at h
    simp only [Bool.and_eq_true] at h
    rcases lt_trichotomy 0 (q.eval p) with hx|hx|hx
    · apply ip _ he h.1.1
      intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hx
      · exact ha m hm
    · apply iz ha _ h.2
      intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hx.symm
      · exact he m hm
    · apply ineg _ he h.1.2
      intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · rw [Lin.eval_neg]
        exact neg_pos.mpr hx
      · exact ha m hm

end Turns.Reversal.Ub.Trop
