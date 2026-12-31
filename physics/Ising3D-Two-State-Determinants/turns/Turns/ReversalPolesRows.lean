import Turns.Residue
import Turns.PressureResidues
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # The primary seven tests in the uniform reversal problem

The original coordinates have order a,b,r,d,e,g,h,i. The same index type
on the coefficient side uses h,g,e,b,a,d,r,Z.
-/
noncomputable section
namespace Turns.Reversal.Poles
open MvPolynomial

abbrev Poly := MvPolynomial (Fin 8) (ZMod 3)
abbrev Pt (K : Type*) := Fin 8 → K

def weight (j : Fin 8) : ℕ := if j.val < 3 then 1 else 2

def order : Fin 13 → ℕ := ![4,12,18,8,24,10,30,14,16,20,22,26,28]

def fourth : Poly :=
  X 1 ^ 4 + X 2 ^ 4 + X 2 ^ 2 * X 3 - X 1 ^ 2 * X 4 +
    X 2 ^ 2 * X 4 - X 4 ^ 2 - X 6 ^ 2 - X 7 ^ 2

def sixth : Poly := X 7 - X 1 ^ 2 - X 4
def row (R : ℕ → Poly) (n : ℕ) : Poly :=
  if n = 4 then fourth else if n = 6 then sixth else R n

def rhs (q : ℤ) (n : ℕ) : ZMod 3 :=
  if n = 18 then Residue.dividedTarget q else (q * Pressure.z n : ℤ)

@[simp] theorem rhs_zero (n : ℕ) : rhs 0 n = 0 := by
  simp [rhs, show Residue.dividedTarget 0 = 0 by decide]

theorem rhs_six (q : ℤ) : rhs q 6 = -(q : ZMod 3) := by
  have hz : Pressure.z 6 = 11 := Euler.z_table_le_twelve 6 (by decide)
  rw [rhs, ite_eq_right (by decide), hz, Int.cast_mul, show (↑(11 : ℤ) : ZMod 3) = -1 by decide]
  ring

def substitute (q : ℤ) : Fin 8 → Poly :=
  ![X 4, X 3, X 6, X 5, X 2, X 1, X 0, X 3 ^ 2 + X 2 - C (q : ZMod 3) * X 7]

def generator (R : ℕ → Poly) (q : ℤ) (j : Fin 13) : Poly :=
  if q = 0 ∧ order j = 4 then 0 else
    eval₂Hom C (substitute q) (row R (order j)) -
      C (rhs q (order j)) * X 7 ^ (order j / Residue.rootExponent (order j) / 2)

def H : Poly :=
  X 6 ^ 4 + X 6 ^ 2 * X 5 + X 6 ^ 2 * X 2 + X 2 ^ 2 - X 0 ^ 2

def target (q : ℤ) : Poly := if q = 0 then H ^ 8 else X 7 ^ 16

def Primary (R : ℕ → Poly) : Prop :=
  ∀ q ∈ ([-8,2,4,5,7,8,0] : List ℤ), target q ∈ Ideal.span (Set.range (generator R q))

def active (n : ℕ) : Prop := 4 ≤ n ∧ n ≤ 30 ∧ 2 ∣ n

theorem active_order (i : Fin 13) : active (order i) := by
  unfold active
  revert i
  decide +kernel

variable {K : Type*} [Field K] [CharP K 3]

def atP (p : Pt K) : Poly →+* K := eval₂Hom (Residue.embed K) p
@[simp] theorem atP_X (p : Pt K) (i : Fin 8) : atP p (X i) = p i := eval₂Hom_X' _ _ _
@[simp] theorem atP_C (p : Pt K) (r : ZMod 3) : atP p (C r) = Residue.embed K r :=
  eval₂Hom_C _ _ _

def chart (p : Pt K) : Pt K := ![p 6, p 5, p 4, p 1, p 0, p 3, p 2, 1]

def Equations (R : ℕ → Poly) (p : Pt K) (q : ℤ) : Prop :=
  ∀ n, active n → (q ≠ 0 ∨ n ≠ 4) →
    (atP p (row R n)) ^ Residue.rootExponent n = Residue.embed K (rhs q n)

def Ordinary (R : ℕ → Poly) (p : Pt K) : Prop :=
  ∀ n, active n → n ≠ 18 → atP p (row R n) = 0

variable {R : ℕ → Poly} {p : Pt K} {q : ℤ}

theorem fourth_after (hi : p 7 = p 1 ^ 2 + p 4) :
    atP p fourth = atP (chart p) H := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  simp [fourth,H,chart,hi]
  linear_combination -(p 1 ^ 2 * p 4 + p 4 ^ 2) * h3

theorem Equations.root (h : Equations R p q) {n : ℕ} (hn : active n) (hu : q ≠ 0 ∨ n ≠ 4) :
    atP p (row R n) = Residue.embed K (rhs q n) := by
  have he := h n hn hu
  unfold Residue.rootExponent at he
  split at he
  · exact Residue.cube_eq he
  · simpa using he

theorem Equations.six (h : Equations R p q) :
    p 7 = p 1 ^ 2 + p 4 - q := by
  have he := h.root (n := 6) ⟨by decide, by decide, by decide⟩ (.inr (by decide))
  rw [rhs_six, map_neg, map_intCast] at he
  simp [row, sixth] at he
  linear_combination he

theorem Equations.eliminate (h : Equations R p q) (f : Poly) :
    atP (chart p) (eval₂Hom C (substitute q) f) = atP p f := by
  unfold atP
  rw [map_eval₂Hom]
  apply eval₂Hom_congr _ _ rfl
  · exact RingHom.ext fun _ => atP_C _ _
  · funext i
    change atP (chart p) (substitute q i) = p i
    fin_cases i <;> simp [substitute, chart, ← h.six]

theorem Equations.ideal (h : Equations R p q) :
    Ideal.span (Set.range (generator R q)) ≤ RingHom.ker (atP (chart p)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, generator]
  split
  · exact map_zero _
  next he =>
    have hu : q ≠ 0 ∨ order j ≠ 4 := by tauto
    rw [map_sub, h.eliminate, h.root (active_order j) hu]
    simp [chart]

theorem unit_false (hc : Primary R) (hq : q ∈ ([-8,2,4,5,7,8] : List ℤ))
    (h : Equations R p q) : False := by
  have hz : q ≠ 0 := by
    rintro rfl
    revert hq
    decide
  have hq' : q ∈ ([-8,2,4,5,7,8,0] : List ℤ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    tauto
  have ht := RingHom.mem_ker.mp (h.ideal (hc q hq'))
  simp [target, hz, chart] at ht

theorem pole_four (hc : Primary R) (h : Equations R p 0) : atP p fourth = 0 := by
  have he := h.six
  simp at he
  have ht := RingHom.mem_ker.mp (h.ideal (hc 0 (by decide)))
  rw [fourth_after he]
  simpa [target] using ht

theorem pole_zero (hc : Primary R) (h : Equations R p 0) : Ordinary R p := by
  intro n hn _
  by_cases he : n = 4
  · subst n
    exact pole_four hc h
  simpa using h.root hn (.inr he)

end Turns.Reversal.Poles
