import Turns.ReversalPolesChartSparse

/-! # Reading the four-variable chart identities from sparse trace data

The natural number coding a monomial has eight base-32 digits for the
exponents in coordinate order, and the remaining digits for its coefficient.
All substitutions are evaluated in the kernel, including i=b²+e.
-/
noncomputable section
namespace Turns.Reversal.Poles.Finite
open MvPolynomial

def mono (a b r d e g h i c : ℕ) : Poly :=
  (c : Poly) * X 0^a * X 1^b * X 2^r * X 3^d * X 4^e * X 5^g * X 6^h * X 7^i

def decode {α : Type} (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) (n : ℕ) : α :=
  f (n%32) ((n/32)%32) ((n/1024)%32) ((n/32768)%32) ((n/1048576)%32)
    ((n/33554432)%32) ((n/1073741824)%32) ((n/34359738368)%32) (n/1099511627776)

def polynomial : List ℕ → Poly := List.rec 0 fun n _ r => decode mono n + r

inductive Chart
  | b (positive : Bool)
  | e (positive : Bool)
  | base

def Chart.assign : Chart → Fin 8 → Poly
  | .b s => bChart s
  | .e s => eChart s
  | .base => baseChart

def binom : ℕ → Chain
  | 0 => [term 0 0 0 0 1]
  | k+1 => let v := binom k
           v ++ times (term 0 0 1 0 1) v

def scalar (s : Bool) : ℕ := if s then 1 else 2

def single (t : Chart) (a b r d e g h i c : ℕ) : Chain :=
  if r = 0 then
    match t with
    | .b s => times (term a d (e+h) g (c * scalar s ^ h)) (binom i)
    | .e s => if b = 0 then [term a d 0 g (c * scalar s ^ h)] else []
    | .base => if b+e+h+i = 0 then [term a d 0 g c] else []
  else []

def restrict (t : Chart) (F : List ℕ) : Chain := F.flatMap (decode (single t))

def neg (F : Chain) : Chain := times (term 0 0 0 0 2) F

theorem two : (2 : Poly) = -1 := by
  have h3 : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  linear_combination h3

theorem single_ev (u : Term) : ev [u] = evTerm u := by
  change evTerm u + 0 = _
  rw [add_zero]

theorem ev_neg (F : Chain) : ev (neg F) = - ev F := by
  rw [neg,ev_times]
  simp [term,evTerm,two]

theorem ev_binom (n : ℕ) : ev (binom n) = (1+X 4)^n := by
  induction n with
  | zero => simp [binom, single_ev,evTerm,term]
  | succ n ih =>
    rw [binom, ev_append, ev_times, ih]
    simp [evTerm,term]
    ring

theorem ev_single (t : Chart) (a b r d e g h i c : ℕ) :
    ev (single t a b r d e g h i c) =
      eval₂Hom C t.assign (mono a b r d e g h i c) := by
  have hz : t.assign 2 = 0 := by cases t <;> rfl
  simp only [mono,map_mul,map_natCast,map_pow,eval₂Hom_X', hz, single]
  by_cases hr : r = 0
  · subst r
    simp only [ite_true,pow_zero,mul_one]
    cases t with
    | b s =>
      have hy : (-X 4 : Poly)^h = (-1 : Poly)^h * (X 4)^h := by rw [← mul_pow, neg_one_mul]
      cases s <;> simp [Chart.assign, bChart, ev_times, evTerm, term, scalar,
        two, ev_binom, pow_add, hy] <;> ring_nf <;> simp
    | e s =>
      by_cases hb : b = 0
      · subst b
        cases s <;> simp [Chart.assign, eChart, single_ev, evTerm, term, scalar, two]
        ring
      · simp [Chart.assign, eChart, hb,zero_pow,ev]
    | base =>
      by_cases hb : b+e+h+i = 0
      · simp only [Nat.add_eq_zero_iff] at hb
        simp [Chart.assign,baseChart,single_ev,evTerm,term,hb.1.1.1,hb.1.1.2,hb.1.2,hb.2]
      simp only [Chart.assign,baseChart,ite_eq_right hb,ev]
      rcases eq_or_ne b 0 with h₁|h₁
      · rcases eq_or_ne e 0 with h₂|h₂
        · rcases eq_or_ne h 0 with h₃|h₃
          · have hi : i ≠ 0 := by omega
            simp [hi,zero_pow]
          · simp [h₃,zero_pow]
        · simp [h₂,zero_pow]
      · simp [h₁,zero_pow]
  · simp [hr,zero_pow,ev]

theorem ev_restrict (t : Chart) (F : List ℕ) :
    ev (restrict t F) = eval₂Hom C t.assign (polynomial F) := by
  induction F with
  | nil => simp [restrict,ev,polynomial]
  | cons n F ih =>
    change ev (decode (single t) n ++ restrict t F) =
      eval₂Hom C t.assign (decode mono n + polynomial F)
    rw [ev_append, ih, map_add]
    exact congrArg (· + _) (ev_single t _ _ _ _ _ _ _ _ _)

theorem check (t : Chart) (F : List ℕ) (G : Chain)
    (hv : zero (restrict t F ++ neg G) = true) :
    eval₂Hom C t.assign (polynomial F) = ev G := by
  have h := ev_zero _ hv
  rwa [ev_append, ev_restrict, ev_neg, ← sub_eq_add_neg, sub_eq_zero] at h

end Turns.Reversal.Poles.Finite
