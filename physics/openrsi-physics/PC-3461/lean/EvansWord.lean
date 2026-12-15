import EvansEncoding

/-! Exact arithmetic for the encoded numerators. The majorant and
the two lower exponent ranges propagate independently of the value. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PC3461.Evans.Symbol

structure Word where
  z : ℤ
  h : ℕ
  r : ℕ
  w : ℕ

namespace Word

def single (l : Layout) (u : Term) : Word :=
  ⟨Term.number l u,u.mass,u.r,u.w⟩

def int (i : ℤ) : Word := ⟨i,i.natAbs,0,0⟩
def plus (x y : Word) : Word := ⟨x.z+y.z,x.h+y.h,max x.r y.r,max x.w y.w⟩
def times (x y : Word) : Word := ⟨x.z*y.z,x.h*y.h,x.r+y.r,x.w+y.w⟩

def power (x : Word) : ℕ → Word
  | 0 => int 1
  | n+1 => (x.power n).times x

def test (l : Layout) (x : Word) : Bool :=
  decide (x.z = 0) && decide (x.r < l.r) && decide (x.w < l.w) &&
    decide (1 < l.base) && decide (2*x.h < l.base)

def Valid (l : Layout) (p : Point) (x : Word) (v : ℝ) : Prop :=
  ∃ a : List Term, (∀ u ∈ a, Term.ok x.r x.w u) ∧
    tally Term.mass a = x.h ∧ tally (Term.number l) a = x.z ∧ tally (Term.val p) a = v

variable {l : Layout} {p : Point} {x y : Word} {a b : ℝ}

theorem valid_single (l : Layout) (p : Point) (u : Term) :
    Valid l p (single l u) (Term.val p u) := by
  exact ⟨[u],by simp [Term.ok,single],by simp [tally,single],by simp [tally,single],
    by simp [tally]⟩

theorem valid_int (l : Layout) (p : Point) (i : ℤ) : Valid l p (int i) (i:ℝ) := by
  convert valid_single l p ⟨i,0,0,0⟩ using 1
  · simp [int,single,Term.number,Term.degree,Term.mass]
  · simp [Term.val]

theorem Valid.plus (hx : Valid l p x a) (hy : Valid l p y b) :
    Valid l p (x.plus y) (a+b) := by
  obtain ⟨u,hu,hc,hd,he⟩ := hx
  obtain ⟨v,hv,hf,hg,hh⟩ := hy
  refine ⟨u++v,?_,?_,?_,?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h|h
    · exact ⟨(hu _ h).1.trans (le_max_left _ _),(hu _ h).2.trans (le_max_left _ _)⟩
    · exact ⟨(hv _ h).1.trans (le_max_right _ _),(hv _ h).2.trans (le_max_right _ _)⟩
  all_goals simp only [tally,List.map_append,List.sum_append,Word.plus] at *; congr 1

theorem Valid.times (hx : Valid l p x a) (hy : Valid l p y b) :
    Valid l p (x.times y) (a*b) := by
  obtain ⟨u,hu,hc,hd,he⟩ := hx
  obtain ⟨v,hv,hf,hg,hh⟩ := hy
  exact ⟨cross u v,cross_ok hu hv, by rw [tally_mul _ mass_prod,hc,hf]; rfl,
    by rw [tally_mul _ (number_prod l),hd,hg]; rfl,by rw [tally_mul _ (val_prod p),he,hh]⟩

theorem Valid.power (hx : Valid l p x a) (n : ℕ) : Valid l p (x.power n) (a^n) := by
  induction n with
  | zero => simpa [Word.power] using valid_int l p 1
  | succ n ih => rw [Word.power,pow_succ]; exact ih.times hx

theorem Valid.zero (hx : Valid l p x a) (ht : test l x = true) : a = 0 := by
  obtain ⟨u,hu,hc,hd,he⟩ := hx
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hz,hr⟩,hw⟩,hb⟩,hm⟩ := ht
  rw [← he]
  exact zero_of_packed p (fun v hv => ⟨(hu _ hv).1.trans_lt hr,(hu _ hv).2.trans_lt hw⟩)
    hb (by rw [hc]; exact hm) (hd.trans hz)

#print axioms Valid.plus
#print axioms Valid.times
#print axioms Valid.zero
end Word
end PC3461.Evans.Symbol
