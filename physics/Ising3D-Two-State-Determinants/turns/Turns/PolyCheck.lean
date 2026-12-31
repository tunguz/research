import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A kernel-readable bivariate certificate. Coefficients in increasing order.
No canonical form, degree bound or leading coefficient hypotheses are needed. -/
namespace Turns.PolyCheck
abbrev Row := List ℤ
abbrev Poly := List Row

noncomputable def evY (y : ℂ) : Row → ℂ
  | [] => 0
  | a :: t => a + y * evY y t

noncomputable def ev (x y : ℂ) : Poly → ℂ
  | [] => 0
  | a :: t => evY y a + x * ev x y t

def plusY : Row → Row → Row
  | [], r => r
  | a :: s, [] => a :: s
  | a :: s, b :: r => (a+b) :: plusY s r

def prodY : Row → Row → Row
  | [], _ => []
  | a :: s, r => plusY (r.map (fun b => a*b)) (0 :: prodY s r)

def plus : Poly → Poly → Poly
  | [], r => r
  | a :: s, [] => a :: s
  | a :: s, b :: r => plusY a b :: plus s r

def prod : Poly → Poly → Poly
  | [], _ => []
  | a :: s, r => plus (r.map (prodY a)) ([] :: prod s r)

def pwr (s : Poly) : ℕ → Poly
  | 0 => [[1]]
  | n+1 => prod s (pwr s n)

def zero (s : Poly) : Bool := s.all fun r => r.all fun a => a == 0

variable (x y : ℂ)

theorem evY_plus (s r : Row) : evY y (plusY s r) = evY y s + evY y r := by
  induction s generalizing r with
  | nil => simp [evY, plusY]
  | cons a s ih =>
    cases r <;> simp [evY, plusY, ih]
    ring

theorem evY_mul (a : ℤ) (r : Row) :
    evY y (r.map fun b => a*b) = a * evY y r := by
  induction r with
  | nil => simp [evY]
  | cons b r ih => simp [evY, ih]; ring

theorem evY_prod (s r : Row) : evY y (prodY s r) = evY y s * evY y r := by
  induction s with
  | nil => simp [evY,prodY]
  | cons a s ih => simp [evY, prodY, evY_plus, evY_mul, ih]; ring

theorem ev_plus (s r : Poly) : ev x y (plus s r) = ev x y s + ev x y r := by
  induction s generalizing r with
  | nil => simp [ev, plus]
  | cons a s ih =>
    cases r <;> simp [ev, plus, evY_plus, ih]
    ring

theorem ev_mul (a : Row) (r : Poly) :
    ev x y (r.map (prodY a)) = evY y a * ev x y r := by
  induction r with
  | nil => simp [ev]
  | cons b r ih => simp [ev, evY_prod, ih]; ring

theorem ev_prod (s r : Poly) : ev x y (prod s r) = ev x y s * ev x y r := by
  induction s with
  | nil => simp [ev,prod]
  | cons a s ih => simp [ev, prod, ev_plus, ev_mul, ih, evY]; ring

theorem ev_pwr (s : Poly) (n : ℕ) : ev x y (pwr s n) = ev x y s ^ n := by
  induction n with
  | zero => simp [pwr, ev, evY]
  | succ n ih => rw [pwr, ev_prod, ih, pow_succ']

theorem evY_zero (s : Row) (h : (s.all fun a => a == 0) = true) : evY y s = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [evY, h.1, ih h.2]

theorem ev_zero (s : Poly) (h : zero s = true) : ev x y s = 0 := by
  unfold zero at h
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [ev, evY_zero y _ h.1, ih h.2]

theorem contradiction (p q r a b c t : Poly) (den : ℤ) (hden : den ≠ 0) (k : ℕ)
    (hc : zero (plus (prod p a) (plus (prod q b) (plus (prod r c)
      (prod [[-den]] (pwr t k))))) = true)
    (hp : ev x y p = 0) (hq : ev x y q = 0) (hr : ev x y r = 0)
    (ht : ev x y t ≠ 0) : False := by
  have h := ev_zero x y _ hc
  simp only [ev_plus, ev_prod, ev_pwr, hp, hq, hr, zero_mul, zero_add] at h
  have hn : (den : ℂ) ≠ 0 := by exact_mod_cast hden
  simp [ev, evY, hn, ht] at h

end Turns.PolyCheck
