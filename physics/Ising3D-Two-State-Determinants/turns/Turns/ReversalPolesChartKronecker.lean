import Turns.ReversalPolesRadSparse
import Turns.CycleFiniteLane
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Multiplication of the r = 1 chart polynomials by integer arithmetic

Only the first four coordinate bounds are needed to recover a monomial.
The fifth coordinate uses the unrestricted quotient. The remaining bound
for the integer evaluation is checked independently by the lane mask.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad.Kronecker

def index (B e : Exp) : ℕ :=
  e.1 + (B.1+1) * (e.2.1 + (B.2.1+1) *
    (e.2.2.1 + (B.2.2.1+1) * (e.2.2.2.1 + (B.2.2.2.1+1)*e.2.2.2.2)))

def unfoldIndex (B : Exp) (k : ℕ) : Exp :=
  let k₁ := k / (B.1+1)
  let k₂ := k₁ / (B.2.1+1)
  let k₃ := k₂ / (B.2.2.1+1)
  (k%(B.1+1), k₁%(B.2.1+1), k₂%(B.2.2.1+1), k₃%(B.2.2.2.1+1), k₃/(B.2.2.2.1+1))

theorem unfold_index {B e : Exp} (he : e ≤ B) : unfoldIndex B (index B e) = e := by
  have hd {x b : ℕ} (h : x ≤ b) (y : ℕ) : (x + (b+1)*y)/(b+1) = y := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos b), Nat.div_eq_of_lt (Nat.lt_succ_of_le h), zero_add]
  obtain ⟨h₁, h₂,h₃,h₄,_⟩ := he
  simp only [unfoldIndex,index,hd h₁,hd h₂,hd h₃,hd h₄,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₁), Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₂),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₃), Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₄)]

theorem index_add (B x y : Exp) : index B (x+y) = index B x + index B y := by
  simp only [index, Prod.fst_add, Prod.snd_add, mul_add]
  ac_rfl

open Polynomial

def poly (B : Exp) : Chain → Polynomial ℕ :=
  List.rec 0 fun u _ v => monomial (index B u.1) u.2 + v

theorem poly_append (B : Exp) (u v : Chain) :
    poly B (u ++ v) = poly B u + poly B v := by
  induction u with
  | nil => simp [poly]
  | cons x l ih => exact (congrArg (monomial (index B x.1) x.2 + ·) ih).trans (add_assoc _ _ _).symm

theorem poly_times (B : Exp) (x : Term) (v : Chain) :
    poly B (times x v) = monomial (index B x.1) x.2 * poly B v := by
  induction v with
  | nil => simp [poly,times]
  | cons t v ih =>
    change monomial (index B (x.1+t.1)) (x.2*t.2) + poly B (times x v) =
      monomial (index B x.1) x.2 * (monomial (index B t.1) t.2 + poly B v)
    rw [index_add,ih,mul_add,monomial_mul_monomial]

theorem poly_mul (B : Exp) (u v : Chain) :
    poly B (mul u v) = poly B u * poly B v := by
  induction u with
  | nil => simp [mul, poly]
  | cons x u ih =>
    change poly B (times x v ++ mul u v) =
      (monomial (index B x.1) x.2 + poly B u)*poly B v
    rw [poly_append,poly_times,ih,add_mul]

def restore (B : Exp) : Polynomial ℕ →ₗ[ℕ] Poly :=
  Polynomial.lsum fun k => (LinearMap.id : ℕ →ₗ[ℕ] ℕ).smulRight (evTerm (unfoldIndex B k,1))

def Covers (B : Exp) (v : Chain) : Prop := ∀ t ∈ v, t.1 ≤ B

theorem restore_poly {B : Exp} {v : Chain} (h : Covers B v) :
    restore B (poly B v) = ev v := by
  induction v with
  | nil => exact map_zero _
  | cons x v ih =>
    change restore B (monomial (index B x.1) x.2 + poly B v) = evTerm x + ev v
    rw [map_add, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), restore,
      Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply, nsmul_eq_mul,
      unfold_index (h x (List.mem_cons_self ..)),evTerm,Nat.cast_one,one_mul,mul_assoc]

theorem restore_zero {B : Exp} {v : Chain} (h : Covers B v)
    (he : ∃ q, poly B v = 3 * q) : ev v = 0 := by
  obtain ⟨q,hq⟩ := he
  have h₃ : ((3 : ℕ) : Poly) = 0 := CharP.cast_eq_zero _ _
  have hs : poly B v = (3 : ℕ) • q := by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hq
  rw [← restore_poly h, hs, LinearMap.map_smul, nsmul_eq_mul, h₃, zero_mul]

def maxN (x y : ℕ) := Nat.add x (Nat.sub y x)

theorem maxN_eq (x y : ℕ) : maxN x y = x ⊔ y := by
  change x + (y - x) = max x y
  omega

def supE (x y : Exp) : Exp :=
  (maxN x.1 y.1, maxN x.2.1 y.2.1, maxN x.2.2.1 y.2.2.1,
    maxN x.2.2.2.1 y.2.2.2.1, maxN x.2.2.2.2 y.2.2.2.2)

theorem supE_eq (x y : Exp) : supE x y = x ⊔ y := by
  simp only [supE, maxN_eq]
  rfl

def bound : Chain → Exp := List.rec 0 fun u _ v => supE u.1 v


theorem covers_bound (v : Chain) : Covers (bound v) v := by
  induction v with
  | nil => exact fun t ht => by cases ht
  | cons t v ih =>
    intro x hx
    change x.1 ≤ supE t.1 (bound v)
    rw [supE_eq]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_sup_left
    exact le_sup_of_le_right (ih x hx)

theorem covers_mul {B : Exp} {u v : Chain} (h : bound u + bound v ≤ B) :
    Covers B (mul u v) := by
  intro t ht
  obtain ⟨x,hx,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  change x.1+y.1 ≤ B
  exact (add_le_add (covers_bound u x hx) (covers_bound v y hy)).trans h

theorem covers_append {B : Exp} {u v : Chain} (hu : Covers B u) (hv : Covers B v) :
    Covers B (u ++ v) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hu t) (hv t)

end Turns.Reversal.Poles.Rad.Kronecker
