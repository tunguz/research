import Turns.ReversalSharedCoords
import Turns.ReversalSharedRadix

/-!
# A scalar recurrence for the integer sample in the shared chart

The state consists of four integer entries, a displacement packed in
three seven-bit fields, a last ray and a remaining length. Each edge
contributes a signed shift or a sum of signed shifts. Only states with
insufficient remaining length to return to the origin are discarded.

The theorem below concerns the recurrence at all listed orders. It does
not assert that its numerical outputs agree with the sparse tables.
-/
namespace Turns.Reversal.Shared.Packing
open Walk

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def plus (p q : Quad) : Quad := ⟨p.a+q.a, p.b+q.b, p.c+q.c, p.d+q.d⟩
def zero : Quad := ⟨0,0,0,0⟩
def one : Quad := ⟨1,0,0,1⟩

/-- Shift the magnitude and restore the sign, avoiding multiplication
by a sparse integer with millions of trailing zero bits. -/
def shift (ω n : ℕ) (z : ℤ) : ℤ :=
  let a : ℤ := ↑(z.natAbs <<< (ω*n))
  if z < 0 then -a else a

lemma shift_eq (ω n : ℕ) (z : ℤ) : shift ω n z = ((2:ℤ)^ω)^n * z := by
  simp only [shift, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Int.natCast_natAbs, ← pow_mul]
  split
  · rename_i h
    rw [abs_of_neg h, neg_mul, neg_neg, mul_comm]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h), mul_comm]

/-- Add the straight, reversed and sum of four perpendicular continuations. -/
def line (ρ ω : ℕ) (p q s t u v : ℤ) :=
  shift ω (2*ρ) (2*(p+s)) + shift ω 1 q + shift ω ρ (2*t) + (shift ω (ρ^2) v - shift ω (ρ^3) u)

def blend (ρ ω : ℕ) (p q w : Quad) : Quad :=
  ⟨p.a + p.c - q.c, p.b + p.d - q.d,
   line ρ ω p.a p.c q.a q.c w.a w.c, line ρ ω p.b p.d q.b q.d w.b w.d⟩

def join (ρ ω : ℕ) (a b c d e f : Quad) : Quad := blend ρ ω a b (plus (plus c d) (plus e f))

def next (ρ ω u : ℕ) (a b c d e f : Quad) : Quad :=
  match u with
  | 0 => join ρ ω a b c d e f
  | 1 => join ρ ω b a c d e f
  | 2 => join ρ ω c d a b e f
  | 3 => join ρ ω d c a b e f
  | 4 => join ρ ω e f a b c d
  | _ => join ρ ω f e a b c d

def dist (x : ℕ) := (x-63)+(63-x)
def origin := 63+128*63+16384*63

def suffix (ρ ω : ℕ) : ℕ → ℕ → ℕ → Quad
  | 0, d, u =>
    if d == origin then next ρ ω u one zero zero zero zero zero else zero
  | n+1, d, u =>
    match d+1 with
    | 0 => zero
    | d+1 =>
    if dist (d%128) + dist (d/128%128) + dist (d/16384) > n+1 then zero else
    next ρ ω u (suffix ρ ω n (d+1) 0) (suffix ρ ω n (d-1) 1)
      (suffix ρ ω n (d+128) 2) (suffix ρ ω n (d-128) 3)
      (suffix ρ ω n (d+16384) 4) (suffix ρ ω n (d-16384) 5)

def rootWith (a w k : ℕ) : ℤ :=
  let p := suffix a w (2*k+3) (origin+1) 0
  p.a + p.d

abbrev root := rootWith 37 192

noncomputable section
def matrix (q : Quad) : Mat ℤ := !![q.a,q.b;q.c,q.d]

lemma matrix_zero : matrix zero = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma matrix_one : matrix one = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma matrix_plus (a b : Quad) : matrix (plus a b) = matrix a + matrix b := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

def A (ρ ω : ℕ) := stdA 1 ((2:ℤ)^ω) (((2:ℤ)^ω)^ρ)
def B (ρ ω : ℕ) := stdB (((2:ℤ)^ω)^ρ) (((2:ℤ)^ω)^(ρ^2)) (((2:ℤ)^ω)^(ρ^3)+2*((2:ℤ)^ω)^(ρ^2)*((2:ℤ)^ω)^ρ)
def C (ρ ω : ℕ) := stdC (((2:ℤ)^ω)^ρ)

private lemma matrix_formula (x r b j : ℤ) (p q w : Quad) :
    matrix ⟨p.a+p.c-q.c, p.b+p.d-q.d,
      r^2*(2*(p.a+q.a)) + x*p.c + r*(2*q.c) + (b*w.c-j*w.a),
      r^2*(2*(p.b+q.b)) + x*p.d + r*(2*q.d) + (b*w.d-j*w.b)⟩ =
    stdA 1 x r * matrix p + stdC r * matrix q + stdB r b (j+2*b*r) * matrix w := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [matrix, stdA, stdC, stdB] <;> ring

lemma matrix_blend (ρ ω : ℕ) (p q w : Quad) :
    matrix (blend ρ ω p q w) = A ρ ω * matrix p + C ρ ω * matrix q + B ρ ω * matrix w := by
  have h := matrix_formula ((2:ℤ)^ω) (((2:ℤ)^ω)^ρ) (((2:ℤ)^ω)^(ρ^2)) (((2:ℤ)^ω)^(ρ^3)) p q w
  rw [← pow_mul ((2:ℤ)^ω) ρ 2, Nat.mul_comm ρ 2] at h
  simp only [blend,line,shift_eq,pow_one]
  exact h

def encode (u : Ray) : ℕ :=
  ![if u.2 then 0 else 1, if u.2 then 2 else 3, if u.2 then 4 else 5] u.1

def advance (d : ℕ) (v : Ray) : ℕ :=
  ![if v.2 then d+1 else d-1, if v.2 then d+128 else d-128,
    if v.2 then d+16384 else d-16384] v.1

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

lemma matrix_next (ρ ω : ℕ) (u : Ray) (p : Ray → Quad) :
    matrix (next ρ ω (encode u)
      (p (0,true)) (p (0,false)) (p (1,true)) (p (1,false)) (p (2,true)) (p (2,false))) =
      ∑ v : Ray, rule (A ρ ω) (C ρ ω) (fun _ _ => B ρ ω) u v * matrix (p v) := by
  rw [Fintype.sum_prod_type]
  rcases u with ⟨i,b⟩
  fin_cases i <;> cases b <;>
    simp [Fin.sum_univ_three,encode,next,join,matrix_plus,matrix_blend,rev,rule,mul_add] <;>
    module

def suffixMatrix (T : Blocks R) : ℕ → ℕ → Ray → Mat R
  | 0, d, u => if d == origin then T u (0,true) else 0
  | n+1, d, u =>
    if dist (d%128) + dist (d/128%128) + dist (d/16384) > n+1 then 0 else
      ∑ v : Ray, T u v * suffixMatrix T n (advance d v) v

lemma matrix_suffix (ρ ω : ℕ) (n d : ℕ) (u : Ray) :
    matrix (suffix ρ ω n d (encode u)) =
      suffixMatrix (rule (A ρ ω) (C ρ ω) (fun _ _ => B ρ ω)) n d u := by
  induction n generalizing d u with
  | zero =>
    rw [suffix, suffixMatrix]
    split
    · let p : Ray → Quad := fun v => if v = (0,true) then one else zero
      refine (matrix_next ρ ω u p).trans ?_
      rw [Finset.sum_eq_single (0,true)]
      · simp [p,matrix_one]
      · intro v _ h
        simp [p,h,matrix_zero]
      · simp
    · exact matrix_zero
  | succ n ih =>
    rw [suffix, suffixMatrix]
    split
    · exact matrix_zero
    let p : Ray → Quad := fun v => suffix ρ ω n (advance d v) (encode v)
    refine (matrix_next ρ ω u p).trans ?_
    apply Finset.sum_congr rfl
    intro v _
    rw [show matrix (p v) = _ from ih (advance d v) v]

def distance (x : Site) : ℕ := (x 0).natAbs + (x 1).natAbs + (x 2).natAbs

def place (x : Site) : ℕ :=
  (x 0 + 63).toNat + 128*(x 1 + 63).toNat + 16384*(x 2 + 63).toNat

theorem distance_step (x : Site) (v : Ray) :
    distance (x + step v) ≤ distance x + 1 ∧ distance x ≤ distance (x + step v) + 1 := by
  rcases v with ⟨i,b⟩
  fin_cases i <;> cases b <;> simp [distance,step] <;> omega

theorem distance_zero (x : Site) : distance x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold distance at h
    ext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    simp [distance]

theorem place_dist (x : Site) (hx : distance x ≤ 36) :
    dist (place x % 128) + dist (place x / 128 % 128) + dist (place x / 16384) = distance x := by
  have hu : place x % 128 = (x 0 + 63).toNat ∧ place x / 128 % 128 = (x 1+63).toNat ∧
      place x / 16384 = (x 2+63).toNat := by
    unfold distance at hx
    unfold place
    omega
  rw [hu.1, hu.2.1, hu.2.2]
  unfold distance at *
  unfold dist
  omega

theorem place_origin (x : Site) (hx : distance x ≤ 36) : place x = origin ↔ x = 0 := by
  constructor
  · intro h
    apply (distance_zero x).mp
    rw [← place_dist x hx, h]
    decide
  · rintro rfl
    rfl

theorem advance_place (x : Site) (hx : distance x ≤ 36) (v : Ray) :
    advance (place x) v = place (x + step v) := by
  rcases v with ⟨i,b⟩
  unfold distance at hx
  fin_cases i <;> cases b <;> simp [advance,place,step] <;> omega

theorem block_one (T : Blocks R) (x : Site) (u v : Ray) :
    walkBlock T 1 u v (step u - x) = if x = 0 then T u v else 0 := by
  rw [walkBlock_succ]
  simp [walkBlock_zero,sub_eq_add_neg, ← add_assoc]
  by_cases hx : x = 0 <;> simp [hx]

theorem block_next (T : Blocks R) (n : ℕ) (x : Site) (u v : Ray) :
    walkBlock T (n+1+1) u v (step u - x) =
      ∑ w : Ray, T u w * walkBlock T (n+1) w v (step w - (x + step w)) := by
  rw [walkBlock_succ]
  simp only [sub_eq_add_neg, neg_add, ← add_assoc, neg_add_cancel, zero_add]
  apply Finset.sum_congr rfl
  intro w _
  rw [add_right_comm, add_neg_cancel, zero_add]

theorem block_outside (T : Blocks R) (n : ℕ) (x : Site) (u v : Ray) (h : n < distance x) :
    walkBlock T (n+1) u v (step u - x) = 0 := by
  induction n generalizing x u with
  | zero =>
    rw [block_one,ite_eq_right (mt (distance_zero x).mpr (Nat.ne_of_gt h))]
  | succ n ih =>
    rw [block_next]
    apply Finset.sum_eq_zero
    intro w _
    have h' := (distance_step x w).2
    rw [ih (x+step w) w (by omega),mul_zero]

theorem suffix_eq_block (T : Blocks R) (n : ℕ) (x : Site) (u : Ray)
    (h : distance x + n ≤ 36) :
    suffixMatrix T n (place x) u = walkBlock T (n+1) u (0,true) (step u - x) := by
  induction n generalizing x u with
  | zero =>
    rw [suffixMatrix,block_one]
    simp [place_origin x (by omega)]
  | succ n ih =>
    rw [suffixMatrix,place_dist x (by omega)]
    split
    · exact (block_outside _ _ _ _ _ (by assumption)).symm
    rw [block_next]
    apply Finset.sum_congr rfl
    intro w _
    have h' := (distance_step x w).1
    rw [advance_place x (by omega),ih (x+step w) w (by omega)]

lemma matrix_root (ρ ω : ℕ) (k : ℕ) (hk : k ≤ 16) :
    matrix (suffix ρ ω (2*k+3) (origin+1) 0) =
      walkBlock (rule (A ρ ω) (C ρ ω) (fun _ _ => B ρ ω)) (2*k+4) Reversal.start Reversal.start 0 := by
  have h := matrix_suffix ρ ω (2*k+3) (origin+1) (0,true)
  have he := suffix_eq_block (rule (A ρ ω) (C ρ ω) (fun _ _ => B ρ ω)) (2*k+3) (step (0,true)) (0,true)
    (by rw [show distance (step (0,true)) = 1 by decide]; omega)
  rw [sub_self] at he
  exact h.trans he

lemma trace_matrix (p : Quad) : (matrix p).trace = p.a + p.d := by
  simp [matrix,Matrix.trace,Fin.sum_univ_two]

/-- The integer sample of the invariant trace polynomial at degree 2k+4.
The recurrence itself is correct at any radix and word size. Recovering
the full polynomial also requires suitable bounds on degrees and coefficients. -/
theorem rootWith_eq (a w k : ℕ) (hk : k ≤ 16) :
    rootWith a w k =
      val 1 ((2:ℤ)^w) ((2^w)^a) ((2^w)^(a^2))
        ((2^w)^(a^3)+2*(2^w)^(a^2)*(2^w)^a) (2*k+4) := by
  rw [rootWith, ← trace_matrix, matrix_root a w k hk, Reversal.rooted_eq, A,B,C,std_coords]
  rfl

theorem root_eq (k : ℕ) (hk : k ≤ 16) :
    root k = val 1 base (base^37) (base^1369) (base^50653+2*base^1369*base^37) (2*k+4) :=
  rootWith_eq 37 192 k hk

end
end Turns.Reversal.Shared.Packing
