import Turns.ReversalMixedWalkBound

/-! Propagation of the bounds through the transfer recurrence. -/
namespace Turns.ReversalMixed.Walks
variable {R : Type*} [CommRing R]
variable {x y z : R} {p : Inputs ℤ} {q : Inputs R}

structure Stable (x y z : R) (n C : ℤ) (a : Vec ℤ) (b : Vec R) : Prop where
  t : Good x y z n C a.t b.t
  x' : Good x y z (n-1) C a.x b.x
  y' : Good x y z (n-1) C a.y b.y
  z' : Good x y z (n-2) C a.z b.z
  u : Good x y z (n-1) C a.u b.u
  v : Good x y z (n-2) C a.v b.v
  w : Good x y z (n-2) C a.w b.w
  q : Good x y z (n-3) C a.q b.q

namespace Good
variable {d e C D a b : ℤ} {u v : R}

lemma widen (h : Good x y z d C a u) (e : ℤ) (hd : d ≤ e := by omega) :
    Good x y z e C a u := h.weaken hd le_rfl

lemma plus (h : Good x y z d C a u) (k : Good x y z e D b v) (hd : e ≤ d := by omega) :
    Good x y z d (C+D) (a+b) (u+v) := h.add (k.widen d hd)

lemma minus (h : Good x y z d C a u) (k : Good x y z e D b v) (hd : e ≤ d := by omega) :
    Good x y z d (C+D) (a-b) (u-v) := h.sub (k.widen d hd)

end Good

namespace Stable
variable {n C D : ℤ} {a b : Vec ℤ} {u v : Vec R}

lemma initial : Stable x y z 0 1 one one := by
  have g : Good x y z 0 1 1 1 := by
    simpa only [Int.cast_one, pow_zero, mul_one, show code 0 0 0 = 0 by decide] using
      (Good.mono (d:=0) (C:=1) (x:=x) (y:=y) (z:=z) 0 0 0 1 (by decide) (by decide)
        (by decide) (by decide))
  constructor
  · exact g
  all_goals exact Good.zero _ _ (by decide)

lemma empty (hn : 0 ≤ C) : Stable x y z n C zero zero := by
  constructor <;> exact Good.zero _ _ hn

lemma add (h : Stable x y z n C a u) (k : Stable x y z n D b v) :
    Stable x y z n (C+D) (plus a b) (plus u v) :=
  ⟨h.t.add k.t,h.x'.add k.x',h.y'.add k.y',h.z'.add k.z',
   h.u.add k.u,h.v.add k.v,h.w.add k.w,h.q.add k.q⟩

lemma weaken (h : Stable x y z n C a u) (hc : C ≤ D) : Stable x y z n D a u :=
  ⟨h.t.weaken le_rfl hc,h.x'.weaken le_rfl hc,h.y'.weaken le_rfl hc,h.z'.weaken le_rfl hc,
   h.u.weaken le_rfl hc,h.v.weaken le_rfl hc,h.w.weaken le_rfl hc,h.q.weaken le_rfl hc⟩

set_option maxHeartbeats 2000000
lemma straight_step (hp : Valid x y z p q) (h : Stable x y z n C a u) :
    Stable x y z (n+1) (1024*C) (straight p a) (straight q u) := by
  have H := hp.h.sub (hp.a.mul hp.c)
  have G := hp.g.sub (hp.a.mul hp.b)
  have bd := hp.b.mul hp.d
  have t := ((G.mul h.y').minus (hp.d.mul h.x')).minus (bd.mul h.z')
  have t' := ((G.mul h.w).minus (hp.d.mul h.v)).minus (bd.mul h.q)
  have X := ((h.t.plus (hp.a.mul h.x')).plus (hp.b.mul h.y')).plus (hp.g.mul h.z')
  have X' := ((h.u.plus (hp.a.mul h.v)).plus (hp.b.mul h.w)).plus (hp.g.mul h.q)
  have Y := (hp.a.mul h.y').plus (hp.d.mul h.z')
  have Y' := (hp.a.mul h.w).plus (hp.d.mul h.q)
  have hc := h.t.nonneg
  constructor
  · exact ((t.plus (hp.c.mul t')).plus (H.mul h.u)).weaken (by omega) (by omega)
  · exact ((X.plus (hp.c.mul X')).plus (H.mul h.v)).weaken (by omega) (by omega)
  · exact ((Y.plus (hp.c.mul Y')).plus (H.mul h.w)).weaken (by omega) (by omega)
  · exact ((h.y'.neg.minus (hp.c.mul h.w)).plus (H.mul h.q)).weaken (by omega) (by omega)
  · exact ((hp.a.mul h.u).minus t').weaken (by omega) (by omega)
  · exact ((hp.a.mul h.v).minus X').weaken (by omega) (by omega)
  · exact ((hp.a.mul h.w).minus Y').weaken (by omega) (by omega)
  · exact ((hp.a.mul h.q).plus h.w).weaken (by omega) (by omega)

lemma back_step (hp : Valid x y z p q) (h : Stable x y z n C a u) :
    Stable x y z (n+1) (8*C) (back p a) (back q u) := by
  have hc := h.t.nonneg
  constructor
  · exact (hp.f.neg.mul h.u).weaken (by omega) (by omega)
  · exact (hp.f.neg.mul h.v).weaken (by omega) (by omega)
  · exact (hp.f.neg.mul h.w).weaken (by omega) (by omega)
  · exact (hp.f.neg.mul h.q).weaken (by omega) (by omega)
  · exact (h.t.plus (hp.c.mul h.u)).weaken (by omega) (by omega)
  · exact (h.x'.plus (hp.c.mul h.v)).weaken (by omega) (by omega)
  · exact (h.y'.plus (hp.c.mul h.w)).weaken (by omega) (by omega)
  · exact (h.z'.plus (hp.c.mul h.q)).weaken (by omega) (by omega)

lemma turn_step (hp : Valid x y z p q) (h : Stable x y z n C a u) :
    Stable x y z (n+1) (128*C) (turn p a) (turn q u) := by
  have I := hp.i.sub (hp.b.mul hp.c)
  have Y := h.u.plus (hp.b.mul h.w)
  have Z := h.v.plus (hp.b.mul h.q)
  have hc := h.t.nonneg
  constructor
  · exact (((hp.e.neg.mul h.y').minus (hp.c.mul (hp.e.mul h.w))).plus (I.mul h.u)).weaken
      (by omega) (by omega)
  · exact (((hp.e.neg.mul h.z').minus (hp.c.mul (hp.e.mul h.q))).plus (I.mul h.v)).weaken
      (by omega) (by omega)
  · exact (((h.t.plus (hp.b.mul h.y')).plus (hp.c.mul Y)).plus (I.mul h.w)).weaken
      (by omega) (by omega)
  · exact (((h.x'.plus (hp.b.mul h.z')).plus (hp.c.mul Z)).plus (I.mul h.q)).weaken
      (by omega) (by omega)
  · exact ((hp.b.mul h.u).plus (hp.e.mul h.w)).weaken (by omega) (by omega)
  · exact ((hp.b.mul h.v).plus (hp.e.mul h.q)).weaken (by omega) (by omega)
  · exact ((hp.b.mul h.w).minus Y).weaken (by omega) (by omega)
  · exact ((hp.b.mul h.q).minus Z).weaken (by omega) (by omega)

lemma combine (hp : Valid x y z p q) {c d e f : Vec ℤ} {w r s t : Vec R}
    (ha : Stable x y z n C a u) (hb : Stable x y z n C b v)
    (hc : Stable x y z n C c w) (hd : Stable x y z n C d r)
    (he : Stable x y z n C e s) (hf : Stable x y z n C f t) :
    Stable x y z (n+1) (C*4096) (join p a b c d e f) (join q u v w r s t) := by
  have hx := ha.t.nonneg
  exact ((add (straight_step hp ha) (back_step hp hb)).add
    (turn_step hp ((hc.add hd).add (he.add hf)))).weaken (by omega)

lemma move (hp : Valid x y z p q) (i : ℕ) {c d e f : Vec ℤ} {w r s t : Vec R}
    (ha : Stable x y z n C a u) (hb : Stable x y z n C b v)
    (hc : Stable x y z n C c w) (hd : Stable x y z n C d r)
    (he : Stable x y z n C e s) (hf : Stable x y z n C f t) :
    Stable x y z (n+1) (C*4096) (next p i a b c d e f) (next q i u v w r s t) := by
  match i with
  | 0 => exact combine hp ha hb hc hd he hf
  | 1 => exact combine hp hb ha hc hd he hf
  | 2 => exact combine hp hc hd ha hb he hf
  | 3 => exact combine hp hd hc ha hb he hf
  | 4 => exact combine hp he hf ha hb hc hd
  | _+5 => exact combine hp hf he ha hb hc hd

lemma recurrence (hp : Valid x y z p q) (m d i : ℕ) :
    Stable x y z (m+1) (4096^(m+1)) (suffix p m d i) (suffix q m d i) := by
  induction m generalizing d i with
  | zero =>
    rw [suffix,suffix,pow_succ,pow_zero,Nat.cast_zero]
    split
    · apply move hp _ initial <;> exact empty (by decide)
    · exact empty (by decide)
  | succ m ih =>
    rw [suffix,suffix,pow_succ _ (m+1),Nat.cast_succ]
    split
    · exact empty (mul_nonneg (pow_nonneg (by decide) _) (by decide))
    · apply move hp <;> exact ih _ _

lemma finish (hp : Valid x y z p q) (h : Stable x y z n C a u) :
    Good x y z n (128*C) (close p a) (close q u) := by
  have hc := h.t.nonneg
  exact (((((((h.t.add h.t).plus (hp.a.mul h.x')).plus (hp.b.mul h.y')).plus
    (hp.g.mul h.z')).plus (hp.c.mul h.u)).plus (hp.h.mul h.v)).plus
    (hp.i.mul h.w)).weaken le_rfl (by omega)

end Stable
end Turns.ReversalMixed.Walks
