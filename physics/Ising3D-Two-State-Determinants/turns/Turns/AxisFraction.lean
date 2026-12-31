import Turns.SparseBase
import Turns.AxisExpr

/-!
# Clearing rational denominators and expanding expressions

The checker is generic in the expression. Neither a choice of column pivots
nor a bound on any coefficient is part of the soundness theorem.
-/

namespace Turns.Sparse

open MvPolynomial

def scale (a : ℤ) (p : Poly) := p.map fun t => (t.1, a * t.2)

def mono (u : Term) (p : Poly) : Poly :=
  p.map (fun v => ((fun i => u.1 i + v.1 i), u.2 * v.2))

def prod (p q : Poly) : Poly := p.flatMap fun u => mono u q

def pwr (p : Poly) : ℕ → Poly
  | 0 => [(fun _ => 0,1)]
  | n+1 => prod p (pwr p n)

theorem ev_scale (a : ℤ) (p : Poly) : ev (scale a p) = a * ev p := by
  induction p with
  | nil => simp [scale, ev]
  | cons t p ih =>
    rw [show scale a (t :: p) = (t.1,a*t.2) :: scale a p from rfl, ev, ev, ih]
    simp only [evTerm, Int.cast_mul, mul_add, mul_assoc]

theorem ev_mono (u : Term) (p : Poly) : ev (mono u p) = evTerm u * ev p := by
  induction p with
  | nil => simp [mono, ev]
  | cons t p ih =>
    simp only [mono, List.map_cons, ev, evTerm_mul, mul_add] at ih ⊢
    rw [ih]

theorem ev_prod (p q : Poly) : ev (prod p q) = ev p * ev q := by
  induction p with
  | nil => simp [prod, ev]
  | cons t p ih =>
    simp only [prod, List.flatMap_cons, ev, ev_append, ev_mono, add_mul] at ih ⊢
    rw [ih]

theorem ev_pwr (p : Poly) (n : ℕ) : ev (pwr p n) = ev p ^ n := by
  induction n with
  | zero => simp [pwr, ev_singleton, evTerm]
  | succ n ih => rw [pwr, ev_prod, ih, pow_succ']

structure Frac where
  D : ℕ
  P : Poly

def expand : Axis.Expr → Frac
  | .const q => ⟨q.den, if q.num = 0 then [] else [(fun _ => 0, q.num)]⟩
  | .var v => ⟨1, [(fun i => if i = v then 1 else 0, 1)]⟩
  | .add a b => let p := expand a; let q := expand b; ⟨p.D * q.D, scale q.D p.P ++ scale p.D q.P⟩
  | .sub a b => let p := expand a; let q := expand b; ⟨p.D * q.D, scale q.D p.P ++ scale (- (p.D : ℤ)) q.P⟩
  | .mul a b => let p := expand a; let q := expand b; ⟨p.D * q.D, prod p.P q.P⟩
  | .neg a => let p := expand a; ⟨p.D, scale (-1) p.P⟩
  | .pow a n => let p := expand a; ⟨p.D ^ n, pwr p.P n⟩

theorem expand_ne (e : Axis.Expr) : (expand e).D ≠ 0 := by
  induction e <;> simp_all [expand, Rat.den_ne_zero]

theorem ev_expand (e : Axis.Expr) : ev (expand e).P = (expand e).D * e.eval := by
  induction e with
  | const q =>
    have eq : (q.num : Axis.Poly) = (q.den : Axis.Poly) * C q := by
      have he : (q.num : ℚ) = (q.den : ℚ) * q := by
        rw [mul_comm, ← div_eq_iff (by exact_mod_cast q.den_ne_zero), Rat.num_div_den]
      simpa only [map_intCast, map_mul, map_natCast] using congrArg (C (σ := Axis.Var)) he
    rw [expand, Axis.Expr.eval, ← eq]
    split <;> simp_all [ev, evTerm]
  | var v =>
    cases v <;> simp [Axis.Expr.eval, expand, ev_singleton, evTerm]
  | pow a n ih =>
    simp only [Axis.Expr.eval, expand, ev_pwr, ih, mul_pow, Nat.cast_pow]
  | add a b ha hb | sub a b ha hb | mul a b ha hb | neg a ha =>
    simp only [Axis.Expr.eval, expand, ev_append, ev_scale, ev_prod, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, Nat.cast_mul, *]
    ring

end Turns.Sparse
