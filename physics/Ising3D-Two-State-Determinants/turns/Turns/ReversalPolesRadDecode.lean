import Turns.ReversalPolesRadSparse

/-!
# Applying the nonzero reversal chart

The primary trace rows use the same packed word format as the r = 0 charts.
Only powers of d and i require actual expansion. The base-three digits are
evaluated separately to exploit the characteristic.
-/
noncomputable section
namespace Turns.Reversal.Poles.Rad
open MvPolynomial

def one : Chain := [term 0 0 0 0 0 1]

def timesPow (q : Chain) : ℕ → Chain
  | 0 => one
  | 1 => q
  | n+2 => mul q (timesPow q (n+1))

theorem ev_timesPow (q : Chain) (n : ℕ) : ev (timesPow q n) = ev q ^ n := by
  induction n with
  | zero => simp [timesPow,one,ev,term,evTerm]
  | succ n ih =>
    cases n with
    | zero => simp [timesPow]
    | succ n => rw [timesPow, ev_mul, ih, pow_succ' _ (n+1)]

def power (q : Chain) (n : ℕ) : Chain :=
  mul (timesPow q (n % 3)) (cube (mul (timesPow q (n/3 % 3)) (cube (timesPow q (n/9)))))

theorem ev_power (q : Chain) (n : ℕ) : ev (power q n) = ev q ^ n := by
  simp only [power, ev_mul, ev_timesPow, ev_cube, ← pow_mul, ← pow_add]
  congr 1
  omega

def d : Chain := [term 0 0 0 0 2 1, term 0 0 2 0 0 2, term 0 0 1 0 0 2, term 0 0 0 0 0 2]
def i : Chain := [term 0 2 0 0 0 1, term 0 0 1 0 0 1]

theorem ev_d : ev d = X 6 ^ 2 - X 4 ^ 2 - X 4 - 1 := by
  simp [d,ev,evTerm,term,Finite.two]
  ring

theorem ev_i : ev i = X 1 ^ 2 + X 4 := by
  simp [i,ev,evTerm,term]

def single (a b _r u e g h v c : ℕ) : Chain :=
  times (term a b e g h c) (mul (power d u) (power i v))

theorem ev_single (a b r u e g h v c : ℕ) :
    ev (single a b r u e g h v c) =
      eval₂Hom C rChart (Finite.mono a b r u e g h v c) := by
  simp only [single, ev_times, ev_mul, ev_power, evTerm, term, ev_d, ev_i, Finite.mono,
    map_mul, map_natCast, map_pow, eval₂Hom_X']
  simp [rChart]
  ring

def restrict (F : List ℕ) := F.flatMap (Finite.decode single)

theorem ev_restrict (F : List ℕ) :
    ev (restrict F) = eval₂Hom C rChart (Finite.polynomial F) := by
  induction F with
  | nil => simp [restrict,ev,Finite.polynomial]
  | cons n F ih =>
    change ev (Finite.decode single n ++ restrict F) =
      eval₂Hom C rChart (Finite.decode Finite.mono n + Finite.polynomial F)
    rw [ev_append, ih, map_add]
    exact congrArg (· + _) (ev_single _ _ _ _ _ _ _ _ _)

theorem restrict_mem {R : ℕ → Poly} {F : List ℕ} {n : ℕ}
    (hn : active n) (h18 : n ≠ 18) (hr : row R n = Finite.polynomial F) :
    ev (restrict F) ∈ subIdeal R rChart := by
  rw [ev_restrict, ← hr]
  exact Ideal.subset_span ⟨n,hn,h18,rfl⟩

theorem row_mem {R : ℕ → Poly} {F : List ℕ} {n : ℕ} (G : Chain)
    (hn : active n) (h18 : n ≠ 18) (hr : row R n = Finite.polynomial F)
    (hv : agree G (restrict F) = true) :
    ev G ∈ subIdeal R rChart := by
  rw [ev_agree hv]
  exact restrict_mem hn h18 hr

end Turns.Reversal.Poles.Rad
