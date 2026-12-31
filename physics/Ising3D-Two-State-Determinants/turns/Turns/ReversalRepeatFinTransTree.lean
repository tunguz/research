import Turns.ReversalRepeatFinLinkBase
import Turns.ReversalFiniteTree
import Turns.ReversalFiniteArchive

/-!
# Sparse comparison for projected homogeneous rows

The comparison collects a signed sum by its six active variable exponents.
Packing uses an injection on all tuples, so the checker needs no separate
bounds on the exponents of any input or intermediate product.
-/

noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans
open MvPolynomial

abbrev Exp := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Term := Exp × ℕ
abbrev Chain := List Term

def term (g d e b m z c : ℕ) : Term := ((g,d,e,b,m,z),c)
def base (i : Exp) : Poly :=
  X 0^i.1 * X 1^i.2.1 * X 2^i.2.2.1 * X 3^i.2.2.2.1 *
    X 4^i.2.2.2.2.1 * X 6^i.2.2.2.2.2
def val (i : Term) : Poly := (i.2 : Poly) * base i.1
def ev (l : Chain) : Poly := (l.map val).sum
def all (l : List Chain) : Poly := (l.map ev).sum

private def pair (a b : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add a b) (Nat.add a b)) a

private lemma pair_lt {a b c d : ℕ} (h : a+b < c+d) : pair a b < pair c d := by
  change (a+b)*(a+b)+a < (c+d)*(c+d)+c
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul, Nat.mul_succ] at hh
  omega

private lemma pair_inj {a b c d : ℕ} (h : pair a b = pair c d) : a=c ∧ b=d := by
  rcases lt_trichotomy (a+b) (c+d) with hlt|heq|hgt
  · exact False.elim ((pair_lt hlt).ne h)
  · change (a+b)*(a+b)+a = (c+d)*(c+d)+c at h
    rw [heq] at h
    omega
  · exact False.elim ((pair_lt hgt).ne h.symm)

def key (g d e b m z : ℕ) := pair (pair (pair g d) (pair e b)) (pair m z)
def pack (i : Exp) : ℕ := key i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2

theorem pack_inj : Function.Injective pack := by
  rintro ⟨g,d,e,b,m,z⟩ ⟨g',d',e',b',m',z'⟩ h
  obtain ⟨hl,hr⟩ := pair_inj h
  obtain ⟨h1,h2⟩ := pair_inj hl
  obtain ⟨hg,hd⟩ := pair_inj h1
  obtain ⟨he,hb⟩ := pair_inj h2
  obtain ⟨hm,hz⟩ := pair_inj hr
  exact Prod.ext hg (Prod.ext hd (Prod.ext he (Prod.ext hb (Prod.ext hm hz))))

abbrev Tree := Conv.Tree ℕ

def put (i : Term) (t : Tree) := t.put (pack i.1) i.2
def addTerms (t : Tree) : Chain → Tree := List.rec t (fun x _ y => put x y)
def collect : List Chain → Tree := List.rec .leaf (fun l _ tr => addTerms tr l)
def clear : Tree → Bool := Conv.Tree.rec true (fun _ v _ _ l r => (v % 3 == 0) && l && r)

private def contrib (k v : ℕ) : Poly := (v : Poly) * base (Function.invFun pack k)

private theorem addTerms_value (t : Tree) (l : Chain) :
    (addTerms t l).fold contrib = ev l + t.fold contrib := by
  induction l with
  | nil => simp [addTerms,ev]
  | cons i l ih =>
    change ((addTerms t l).put (pack i.1) i.2).fold contrib = _
    rw [Conv.Tree.fold_put _ (by intros; simp [contrib,add_mul]), ih]
    simp [contrib, Function.leftInverse_invFun pack_inj _, ev,val,add_assoc]

private theorem collect_value (l : List Chain) : (collect l).fold contrib = all l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (addTerms (collect l) i).fold contrib = _
    rw [addTerms_value, ih]
    simp [all]

private theorem clear_sound (t : Tree) (h : clear t = true) : t.fold contrib = 0 := by
  induction t with
  | leaf => rfl
  | node k v l r il ir =>
    change (v % 3 == 0 && clear l && clear r) = true at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have hv : (v : Poly) = 0 := (CharP.cast_eq_zero_iff Poly 3 v).mpr
      (Nat.dvd_of_mod_eq_zero h.1.1)
    rw [Conv.Tree.fold, il h.1.2, ir h.2]
    simp [contrib,hv]

theorem checked (l : List Chain) (h : clear (collect l) = true) : all l = 0 := by
  rw [← collect_value]
  exact clear_sound _ h

end Turns.Reversal.Poles.Secondary.Trans
