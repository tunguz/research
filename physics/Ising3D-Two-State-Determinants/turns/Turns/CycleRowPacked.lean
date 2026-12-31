import Turns.CycleRowBridge
import Turns.CycleRowPack

/-! # Packed trace recursion in characteristic three

Off-diagonal channels carry one fewer unit of weight.
Negative coefficients use positive multiples modulo three. -/

namespace Turns.CycleRow.Fast
open CycleFinite (Exp term)
open Residue (Poly)
open MvPolynomial (X)
open Walk (Ray rev)

abbrev Slot := ℕ × ℕ
abbrev Vector := Channels Slot

def plus (u v : Slot) : Slot := (u.1 + v.1, u.2 + v.2)
def times (u v : Slot) : Slot := (u.1 * v.1, u.2 * v.2)
def neg (u : Slot) : Slot := plus u u
def atom (B w : ℕ) (e : Exp) : Slot := (1 <<< (w * idx B e),1)
def one : Slot := (1,1)
def join (f g : Vector) : Vector := fun j => plus (f j) (g j)
def Rep (B w j : ℕ) (s : Slot) (p : Poly) : Prop := Valid B w j s.1 s.2 p

def a (B w : ℕ) := atom B w ⟨1,0,0,0,0,0⟩
theorem rep_a (B w : ℕ) : Rep B w 1 (a B w) (X .a) := by
  simpa [Rep,a,atom,CycleFinite.weight,term] using Valid.atom B w 1 ⟨1,0,0,0,0,0⟩

def b (B w : ℕ) := atom B w ⟨0,1,0,0,0,0⟩
theorem rep_b (B w : ℕ) : Rep B w 1 (b B w) (X .b) := by
  simpa [Rep,b,atom,CycleFinite.weight,term] using Valid.atom B w 1 ⟨0,1,0,0,0,0⟩

def x (B w : ℕ) := atom B w ⟨0,0,1,0,0,0⟩
theorem rep_x (B w : ℕ) : Rep B w 1 (x B w) (X .x) := by
  simpa [Rep,x,atom,CycleFinite.weight,term] using Valid.atom B w 1 ⟨0,0,1,0,0,0⟩

def y (B w : ℕ) := atom B w ⟨0,0,0,1,0,0⟩
theorem rep_y (B w : ℕ) : Rep B w 1 (y B w) (X .y) := by
  simpa [Rep,y,atom,CycleFinite.weight,term] using Valid.atom B w 1 ⟨0,0,0,1,0,0⟩

def c (B w : ℕ) := atom B w ⟨0,0,0,0,1,0⟩
theorem rep_c (B w : ℕ) : Rep B w 1 (c B w) (X .c) := by
  simpa [Rep,c,atom,CycleFinite.weight,term] using Valid.atom B w 1 ⟨0,0,0,0,1,0⟩

def d (B w : ℕ) := atom B w ⟨0,0,0,0,0,1⟩
theorem rep_d (B w : ℕ) : Rep B w 2 (d B w) (X .d) := by
  simpa [Rep,d,atom,CycleFinite.weight,term] using Valid.atom B w 1 ⟨0,0,0,0,0,1⟩

def left (D A H k : Slot) (f : Vector) : Vector :=
  ![plus (plus (times A (f 0)) (neg (times H (f 1)))) (times (times k D) (f 2)),
    plus (plus (times A (f 1)) (times H (f 0))) (neg (times (times k D) (f 3))),
    plus (plus (times A (f 2)) (neg (times H (f 3)))) (times k (f 0)),
    plus (plus (times A (f 3)) (times H (f 2))) (neg (times k (f 1)))]

def turn (B w : ℕ) (r s : Ray) (f : Vector) : Vector :=
  if r = s then left (d B w) (a B w) (b B w) 0 f
  else if rev r = s then left (d B w) (c B w) (neg (c B w)) 0 f
  else left (d B w) (x B w) (y B w) (if s.1 = r.1+1 then one else neg one) f

def first (B w : ℕ) (r t : Ray) : Vector := turn B w r t ![one,0,0,0]

def extend (B w : ℕ) (r : Ray) (f : Ray → Vector) : Vector :=
  let g := fun s => turn B w r s (f s)
  join (join (g (0,false)) (g (0,true)))
    (join (join (g (1,false)) (g (1,true))) (join (g (2,false)) (g (2,true))))

theorem rep_one (B w : ℕ) : Rep B w 0 one 1 := by
  simpa [Rep,one,CycleFinite.weight,term,idx] using Valid.atom B w 1 ⟨0,0,0,0,0,0⟩

variable {B w j k : ℕ} {u v : Slot} {p q : Poly}

theorem Rep.zero (B w j : ℕ) : Rep B w j 0 0 := Valid.zero B w j

theorem Rep.plus (h : Rep B w j u p) (h' : Rep B w j v q) :
    Rep B w j (Fast.plus u v) (p+q) := Valid.add h h'

theorem Rep.times (h : Rep B w j u p) (h' : Rep B w k v q) :
    Rep B w (j+k) (Fast.times u v) (p*q) := Valid.mul h h'

theorem Rep.neg (h : Rep B w j u p) : Rep B w j (Fast.neg u) (-p) := by
  have he : -p = p+p := by
    apply neg_eq_iff_add_eq_zero.mpr
    have h3 : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
    linear_combination p * h3
  rw [he]
  exact h.plus h

structure Sound (B w j : ℕ) (u : Vector) (f : Channels Poly) : Prop where
  p₀ : Rep B w (j+1) (u 0) (f 0)
  p₁ : Rep B w (j+1) (u 1) (f 1)
  p₂ : Rep B w j (u 2) (f 2)
  p₃ : Rep B w j (u 3) (f 3)

variable {f g : Channels Poly} {m t : Vector}

theorem Sound.zero (B w j : ℕ) : Sound B w j 0 0 :=
  ⟨Rep.zero _ _ _, Rep.zero _ _ _, Rep.zero _ _ _, Rep.zero _ _ _⟩

theorem Sound.add (h : Sound B w j m f) (h' : Sound B w j t g) :
    Sound B w j (join m t) (f+g) :=
  ⟨h.p₀.plus h'.p₀,h.p₁.plus h'.p₁,h.p₂.plus h'.p₂,h.p₃.plus h'.p₃⟩

theorem Sound.left' {D : Slot} {δ : Poly} {A H K : Slot} {α β κ : Poly}
    (h : Sound B w j m f)
    (ha : Rep B w 1 A α) (hb : Rep B w 1 H β) (hk : Rep B w 0 K κ) (hD : Rep B w 2 D δ) :
    Sound B w (j+1) (Fast.left D A H K m) (advance δ α β κ f) := by
  have hd := hk.times hD
  have h₁ : 1 + (j+1) = j+1+1 := by omega
  have h₂ : 0+2+j = j+1+1 := by omega
  have h₃ : 1 + j = j+1 := by omega
  have h₄ : 0+(j+1) = j+1 := by omega
  constructor
  · have u := (ha.times h.p₀).plus (hb.times h.p₁).neg
    have v := hd.times h.p₂
    rw [h₁] at u
    rw [h₂] at v
    simpa [Fast.left,advance,sub_eq_add_neg] using u.plus v
  · have u := (ha.times h.p₁).plus (hb.times h.p₀)
    have v := (hd.times h.p₃).neg
    rw [h₁] at u
    rw [h₂] at v
    simpa [Fast.left,advance,sub_eq_add_neg] using u.plus v
  · have u := (ha.times h.p₂).plus (hb.times h.p₃).neg
    have v := hk.times h.p₀
    rw [h₃] at u
    rw [h₄] at v
    simpa [Fast.left,advance,sub_eq_add_neg] using u.plus v
  · have u := (ha.times h.p₃).plus (hb.times h.p₂)
    have v := (hk.times h.p₁).neg
    rw [h₃] at u
    rw [h₄] at v
    simpa [Fast.left,advance,sub_eq_add_neg] using u.plus v

theorem Sound.left {A H K : Slot} {α β κ : Poly}
    (h : Sound B w j m f)
    (ha : Rep B w 1 A α) (hb : Rep B w 1 H β) (hk : Rep B w 0 K κ) :
    Sound B w (j+1) (Fast.left (d B w) A H K m) (advance (X .d) α β κ f) :=
  h.left' ha hb hk (rep_d B w)

theorem first_aux' {D : Slot} {δ : Poly} {A H K : Slot} {α β κ : Poly}
    (ha : Rep B w 1 A α) (hb : Rep B w 1 H β) (hk : Rep B w 0 K κ) :
    Sound B w 0 (left D A H K ![one,0,0,0]) (advance δ α β κ start) := by
  constructor
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using ha
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using hb
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using hk
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using Rep.zero B w 0

theorem first_aux {A H K : Slot} {α β κ : Poly}
    (ha : Rep B w 1 A α) (hb : Rep B w 1 H β) (hk : Rep B w 0 K κ) :
    Sound B w 0 (left (d B w) A H K ![one,0,0,0]) (advance (X .d) α β κ start) := by
  constructor
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using ha
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using hb
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using hk
  · simpa [left, advance, start, times, plus, neg, one, Prod.zero_eq_mk] using Rep.zero B w 0

theorem Sound.turn (h : Sound B w j m f) (r s : Ray) :
    Sound B w (j+1) (Fast.turn B w r s m) (prepend X r s f) := by
  unfold Fast.turn prepend
  split_ifs
  · exact h.left (rep_a _ _) (rep_b _ _) (Rep.zero _ _ _)
  · exact h.left (rep_c _ _) (rep_c _ _).neg (Rep.zero _ _ _)
  · exact h.left (rep_x _ _) (rep_y _ _) (rep_one _ _)
  · exact h.left (rep_x _ _) (rep_y _ _) (rep_one _ _).neg

theorem first_ok (B w : ℕ) (r s : Ray) :
    Sound B w 0 (first B w r s) (prepend X r s start) := by
  unfold first turn prepend
  split_ifs
  · exact first_aux (rep_a _ _) (rep_b _ _) (Rep.zero _ _ _)
  · exact first_aux (rep_c _ _) (rep_c _ _).neg (Rep.zero _ _ _)
  · exact first_aux (rep_x _ _) (rep_y _ _) (rep_one _ _)
  · exact first_aux (rep_x _ _) (rep_y _ _) (rep_one _ _).neg

theorem extend_ok {F : Ray → Channels Poly} {G : Ray → Vector}
    (r : Ray) (h : ∀ s, Sound B w j (G s) (F s)) :
    Sound B w (j+1) (extend B w r G) (∑ s : Ray, prepend X r s (F s)) := by
  let H := fun s => (h s).turn r s
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  simpa only [extend, add_comm, add_left_comm, add_assoc] using
    ((H (0,false)).add (H (0,true))).add
      (((H (1,false)).add (H (1,true))).add ((H (2,false)).add (H (2,true))))

end Turns.CycleRow.Fast
