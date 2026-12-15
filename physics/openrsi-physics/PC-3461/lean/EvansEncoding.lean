import EvansPacking
import Mathlib.Basic.Real.Basic

/-! Injective testing of integer polynomial identities in r,w,m. A
mixed-radix exponent records the three powers. A separate majorant on
the sum of the absolute coefficients excludes cancellation by carries.
The list of expanded terms exists only in the soundness proof. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Polynomial Finset
namespace PC3461.Evans.Symbol

structure Layout where
  base : ℕ
  r : ℕ
  w : ℕ

structure Term where
  c : ℤ
  r : ℕ
  w : ℕ
  m : ℕ

structure Point where
  r : ℝ
  w : ℝ
  m : ℝ

def Term.degree (u : Term) (l : Layout) := u.r + l.r * (u.w + l.w * u.m)
def Term.number (l : Layout) (u : Term) : ℤ := u.c * (l.base:ℤ)^u.degree l
noncomputable def Term.val (p : Point) (u : Term) :=
  (u.c:ℝ) * (p.r^u.r * p.w^u.w * p.m^u.m)
def Term.prod (u v : Term) : Term := ⟨u.c*v.c,u.r+v.r,u.w+v.w,u.m+v.m⟩
def Term.mass (u : Term) := u.c.natAbs
def Term.ok (r w : ℕ) (u : Term) := u.r ≤ r ∧ u.w ≤ w

def tally {R : Type} [AddMonoid R] (f : Term → R) (x : List Term) := (x.map f).sum
def cross (x y : List Term) := x.flatMap fun u => y.map u.prod

theorem tally_mul {R : Type} [Semiring R] (f : Term → R)
    (h : ∀ u v, f (u.prod v) = f u * f v) (x y : List Term) :
    tally f (cross x y) = tally f x * tally f y := by
  have hm (u : Term) : tally f (y.map u.prod) = f u * tally f y := by
    induction y with
    | nil => simp [tally]
    | cons v z ih =>
      simp only [tally, List.map_cons, List.sum_cons, h, mul_add] at *
      rw [ih]
  induction x with
  | nil => simp [tally,cross]
  | cons u z ih =>
    rw [cross,List.flatMap_cons,tally,List.map_append,List.sum_append]
    change tally f (y.map u.prod) + tally f (cross z y) = _
    rw [hm,ih]
    simp [tally, add_mul]

theorem cross_ok {a b c d : ℕ} {x y : List Term}
    (hx : ∀ u ∈ x, Term.ok a b u) (hy : ∀ v ∈ y, Term.ok c d v) :
    ∀ w ∈ cross x y, Term.ok (a+c) (b+d) w := by
  intro w hw
  obtain ⟨u,hu,hv1⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv1
  exact ⟨Nat.add_le_add (hx u hu).1 (hy v hv).1,Nat.add_le_add (hx u hu).2 (hy v hv).2⟩

theorem mass_prod (u v : Term) : (u.prod v).mass = u.mass * v.mass :=
  Int.natAbs_mul _ _

theorem number_prod (l : Layout) (u v : Term) :
    Term.number l (u.prod v) = Term.number l u * Term.number l v := by
  have he : (u.prod v).degree l = u.degree l + v.degree l := by
    simp only [Term.degree,Term.prod]; ring
  rw [Term.number, he, pow_add]
  simp only [Term.prod,Term.number]
  ring

theorem val_prod (p : Point) (u v : Term) :
    Term.val p (u.prod v) = Term.val p u * Term.val p v := by
  simp only [Term.val,Term.prod,Int.cast_mul,pow_add]
  ring

noncomputable section

def packed (l : Layout) (x : List Term) : ℤ[X] :=
  tally (fun u => C u.c * X^(u.degree l)) x

theorem packed_val (l : Layout) (x : List Term) :
    eval (l.base:ℤ) (packed l x) = tally (Term.number l) x := by
  induction x with
  | nil => simp [packed,tally]
  | cons u x ih =>
    simp only [packed,tally,List.map_cons,List.sum_cons,eval_add,eval_mul,eval_pow,eval_C,
      eval_X,Term.number] at *
    rw [ih]

theorem packed_small (l : Layout) (x : List Term) (i : ℕ) :
    |(packed l x).coeff i| ≤ ((tally Term.mass x:ℕ) : ℤ) := by
  induction x with
  | nil => simp [packed,tally]
  | cons u x ih =>
    simp only [packed,tally,List.map_cons,List.sum_cons,coeff_add,coeff_C_mul_X_pow,
      Nat.cast_add] at *
    apply (abs_add_le _ _).trans (add_le_add ?_ ih)
    split <;> simp [Term.mass]

def read (l : Layout) (p : Point) (i : ℕ) :=
  p.r^(i%l.r) * p.w^((i/l.r)%l.w) * p.m^(i/l.r/l.w)

theorem read_degree {l : Layout} (p : Point) {u : Term} (hr : u.r < l.r) (hw : u.w < l.w) :
    (u.c:ℝ) * read l p (u.degree l) = Term.val p u := by
  have ha := Nat.zero_lt_of_lt hr
  have hb := Nat.zero_lt_of_lt hw
  simp only [read, Term.val, Term.degree, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hw,
    Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hw]

theorem read_packed (l : Layout) (p : Point) {x : List Term}
    (h : ∀ u ∈ x, u.r < l.r ∧ u.w < l.w)
    (n : ℕ) (hn : ∀ u ∈ x, u.degree l < n) :
    ∑ i ∈ range n, ((packed l x).coeff i:ℝ) * read l p i = tally (Term.val p) x := by
  induction x with
  | nil => simp [packed,tally]
  | cons u x ih =>
    have hu := h u (List.mem_cons_self ..)
    have hx := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      (fun v hv => hn v (List.mem_cons_of_mem _ hv))
    have hm : u.degree l ∈ range n := mem_range.mpr (hn u (List.mem_cons_self ..))
    simp only [packed,tally,List.map_cons,List.sum_cons,coeff_add,coeff_C_mul_X_pow,
      Int.cast_add, add_mul, sum_add_distrib, apply_ite (Int.cast (R := ℝ)),Int.cast_zero,ite_mul,
      zero_mul,sum_ite_eq',hm,ite_true] at *
    rw [hx,read_degree _ hu.1 hu.2]

theorem zero_of_packed {l : Layout} (p : Point) {x : List Term}
    (h : ∀ u ∈ x, u.r < l.r ∧ u.w < l.w) (hb : 1 < l.base)
    (hc : 2 * tally Term.mass x < l.base) (he : tally (Term.number l) x = 0) :
    tally (Term.val p) x = 0 := by
  let n := (packed l x).natDegree+1
  have hp : Pack.Bound (packed l x) n (tally Term.mass x) :=
    ⟨Nat.lt_succ_self _, packed_small _ _⟩
  have hz : Pack.Bound 0 n (tally Term.mass x) :=
    ⟨by simp [n],by simp⟩
  have h0 := Pack.eval_injective hb hc hp hz (by rw [packed_val, he,eval_zero])
  let m := (x.map fun u => u.degree l).sum + 1
  have hm (u) (hu : u ∈ x) : u.degree l < m := by
    exact Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun v => Term.degree v l) hu))
  rw [← read_packed l p h m hm, h0]
  simp

#print axioms read_packed
#print axioms zero_of_packed
end
end PC3461.Evans.Symbol
