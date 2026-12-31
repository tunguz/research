import Turns.ReversalPolesChartCombine

/-!
# A five-variable ternary checker for the r = 1 chart

Keep exponents of a,b,e,g,h directly. This specializes the exact ternary
checker of ReversalPolesChartSparse to the other chart. The powers in the
Frobenius step are applied termwise, so that three successive reductions
need no expansion of a dense twenty-seventh power.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad
open MvPolynomial

abbrev Exp := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Term := Exp × ℕ
abbrev Chain := List Term

def term (a b e g h c : ℕ) : Term := ((a,b,e,g,h),c)

def evTerm (i : Term) : Poly :=
  (i.2 : Poly) * X 0 ^ i.1.1 * X 1 ^ i.1.2.1 * X 4 ^ i.1.2.2.1 * X 5 ^ i.1.2.2.2.1 * X 6 ^ i.1.2.2.2.2

def ev : Chain → Poly := List.rec 0 (fun t _ r => evTerm t + r)

theorem ev_append (p q : Chain) : ev (p ++ q) = ev p + ev q := by
  induction p with
  | nil => simp [ev]
  | cons i p ih => exact (congrArg (evTerm i + ·) ih).trans (add_assoc _ _ _).symm

def tmul (u v : Term) : Term :=
  term (u.1.1 + v.1.1) (u.1.2.1 + v.1.2.1) (u.1.2.2.1 + v.1.2.2.1)
    (u.1.2.2.2.1 + v.1.2.2.2.1) (u.1.2.2.2.2 + v.1.2.2.2.2) (u.2 * v.2)

theorem evTerm_mul (u v : Term) : evTerm (tmul u v) = evTerm u * evTerm v := by
  simp only [evTerm, tmul, term, pow_add, Nat.cast_mul]
  ac_rfl

def times (u : Term) (v : Chain) : Chain := v.map (tmul u)
def mul (u v : Chain) : Chain := u.flatMap fun t => times t v

theorem ev_times (u : Term) (v : Chain) : ev (times u v) = evTerm u * ev v := by
  induction v with
  | nil => simp [times,ev]
  | cons t v ih =>
    change evTerm (tmul u t) + ev (times u v) = evTerm u * (evTerm t + ev v)
    rw [evTerm_mul, ih, mul_add]

theorem ev_mul (u v : Chain) : ev (mul u v) = ev u * ev v := by
  induction u with
  | nil => simp [mul,ev]
  | cons t u ih =>
    change ev (times t v ++ mul u v) = (evTerm t + ev u) * ev v
    rw [ev_append,ev_times,ih, add_mul]

/- The key function uses kernel primitives. At a fixed sum, the first
coordinate recovers the pair. The intervals for different sums are disjoint. -/
private def pair (a b : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add a b) (Nat.add a b)) a

private lemma pair_lt {a b c d : ℕ} (h : a + b < c + d) : pair a b < pair c d := by
  change (a + b) * (a + b) + a < (c + d) * (c + d) + c
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul, Nat.mul_succ] at hh
  omega

private lemma pair_inj {a b c d : ℕ} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rcases lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
  · exact False.elim ((pair_lt hlt).ne h)
  · change (a + b) * (a + b) + a = (c + d) * (c + d) + c at h
    rw [heq] at h
    omega
  · exact False.elim ((pair_lt hgt).ne h.symm)

private def pack (f : Exp) : ℕ := pair (pair f.1 f.2.1) (pair f.2.2.1 (pair f.2.2.2.1 f.2.2.2.2))

private theorem pack_injective : Function.Injective pack := by
  rintro ⟨a,b,e,g,t⟩ ⟨a',b',e',g',t'⟩ h
  obtain ⟨had,heg⟩ := pair_inj h
  obtain ⟨ha,hd⟩ := pair_inj had
  obtain ⟨he,hgt⟩ := pair_inj heg
  obtain ⟨hg,ht⟩ := pair_inj hgt
  exact Prod.ext ha (Prod.ext hd (Prod.ext he (Prod.ext hg ht)))

private def unpack := Function.invFun pack

private theorem unpack_pack (f : Exp) : unpack (pack f) = f :=
  Function.leftInverse_invFun pack_injective f

/- Multiplicative hashing modulo 2^64 is used only to choose branches.
The key stored and compared for equality always has full precision. -/
private def orderKey (k : ℕ) : ℕ :=
  Nat.mod (Nat.mul k 11400714819323198485) 18446744073709551616

private inductive Tree where
  | leaf
  | node (k : ℕ) (v : ℕ) (l r : Tree)

/- Primitive recursors keep the kernel reduction small by avoiding auxiliary
course-of-values data at every node. -/
private def insert (k : ℕ) (v : ℕ) : Tree → Tree := Tree.rec
  (.node k v .leaf .leaf)
  (fun j w l r il ir =>
    bif Nat.beq k j then .node j (Nat.add v w) l r
    else bif Nat.blt (orderKey k) (orderKey j) then .node j w il r else .node j w l ir)

private def collect : Chain → Tree :=
  List.rec Tree.leaf fun t _ tr => insert (pack t.1) t.2 tr

private def allZero : Tree → Bool :=
  Tree.rec true fun _ v _ _ l r => v % 3 == 0 && l && r

/-- Check that the sum of the coefficients of each monomial vanishes. -/
def zero (s : Chain) : Bool := allZero (collect s)

private def val : Tree → Poly
  | .leaf => 0
  | .node k v l r => evTerm (unpack k, v) + val l + val r

private theorem evTerm_add (f : Exp) (v w : ℕ) :
    evTerm (f, v + w) = evTerm (f, v) + evTerm (f, w) := by
  simp only [evTerm, Nat.cast_add, add_mul]

private theorem insert_val (k : ℕ) (v : ℕ) (t : Tree) :
    val (insert k v t) = evTerm (unpack k, v) + val t := by
  induction t with
  | leaf => simp [insert, val]
  | node j w l r il ir =>
    change val (bif Nat.beq k j then .node j (Nat.add v w) l r else
      bif Nat.blt (orderKey k) (orderKey j) then .node j w (insert k v l) r
      else .node j w l (insert k v r)) = _
    cases h : Nat.beq k j
    · cases Nat.blt (orderKey k) (orderKey j) <;> simp [val, il, ir] <;> ac_rfl
    · have he : k = j := Nat.eq_of_beq_eq_true h
      subst j
      change val (.node k (v + w) l r) = _
      simp [val, evTerm_add, add_assoc]

private theorem collect_val (s : Chain) : val (collect s) = ev s := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    change val (insert (pack u.1) u.2 (collect s)) = _
    rw [insert_val, unpack_pack, ih, ev, Prod.mk.eta]; rfl

private theorem val_zero (t : Tree) (h : allZero t = true) : val t = 0 := by
  induction t with
  | leaf => rfl
  | node k v l r il ir =>
    change (v % 3 == 0 && allZero l && allZero r) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hz : (v : Poly) = 0 := (CharP.cast_eq_zero_iff Poly 3 v).mpr
      (Nat.dvd_of_mod_eq_zero h.1.1)
    simp [val, evTerm, hz, il h.1.2, ir h.2]

theorem ev_zero (s : Chain) (h : zero s = true) : ev s = 0 := by
  rw [← collect_val]
  exact val_zero _ h


def cubeTerm (m : Term) : Term := tmul (tmul m m) m

def cube (v : Chain) : Chain := v.map cubeTerm

theorem ev_cube (v : Chain) : ev (cube v) = ev v ^ 3 := by
  induction v with
  | nil => simp [cube, ev]
  | cons t v ih =>
    change evTerm (cubeTerm t) + ev (cube v) = (evTerm t + ev v) ^ 3
    rw [add_pow_char, cubeTerm, evTerm_mul, evTerm_mul, ih, pow_succ (evTerm t) 2, pow_two]

def neg (v : Chain) := times (term 0 0 0 0 0 2) v

theorem ev_neg (v : Chain) : ev (neg v) = -ev v := by
  rw [neg,ev_times]
  simp [term,evTerm,Finite.two]

/-- Verification uses coefficientwise reduction, without a degree bound. -/
def agree (v w : Chain) := zero (v ++ neg w)

theorem ev_agree {v w : Chain} (h : agree v w = true) : ev v = ev w := by
  have e := ev_zero _ h
  rwa [ev_append,ev_neg,← sub_eq_add_neg,sub_eq_zero] at e

end Turns.Reversal.Poles.Rad
