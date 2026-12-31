import Turns.Sparse
import Turns.AxisCombine
import Turns.PressureResidues
import Turns.WalkSpinCutoff

/-!
# Exact spinor certificates by polynomial multiplication

Write Sₙ for the normalized spinor trace and zₙ for the normalized Ising
coefficient. The relation we check is

  ∑ Wᵢ Sₙ₍ᵢ₎ = (den S₄² + ∑ zₙ₍ᵢ₎ Wᵢ) S₄.

The separate checks below split both sides into small groups of products.
The witness groups terms by weight to reduce peak memory. The proof needs
no homogeneity information. The two lists of labels must be permutations
of each other, except for one extra copy of label 0 on the right,
representing den S₄². Every scalar operation in the checks is on
arbitrary-precision integers.
-/

namespace Turns.SpinCertSharp
open MvPolynomial

abbrev Rows := ℕ → Sparse.Poly
abbrev Group := List ℕ × List ℕ

def order (i : ℕ) : ℕ := 2 * (i % 6) + 4

def left (r w : Rows) (keys : List ℕ) : Sparse.Poly :=
  keys.flatMap fun i => Sparse.prod (r (order i)) (w i)

def right (r w : Rows) (keys : List ℕ) : Sparse.Poly :=
  keys.flatMap fun i =>
    Sparse.prod (Sparse.scale (Residue.pressure (order i)) (r 4)) (w i)

/-- Verify both sides for one group of the exact identity. -/
noncomputable def check (r w : Rows) (g : Group) : Bool :=
  Sparse.zero (left r w g.1 ++ Sparse.scale (-1) (right r w g.2))

def sorted (l : List ℕ) : List ℕ := List.insertionSort (· ≤ ·) l

def extra (d : ℤ) (r : Rows) : Sparse.Poly := Sparse.scale d (Sparse.prod (r 4) (r 4))

structure Certificate (r : Rows) : Prop where
  verified : ∃ (w : Rows) (den : ℤ) (gs : List Group),
    den ≠ 0 ∧ w 0 = extra den r ∧
    sorted (gs.flatMap Prod.snd) = sorted (0 :: gs.flatMap Prod.fst) ∧
    ∀ g ∈ gs, check r w g = true

variable (p : Axis.Var → ℂ) (μ : ℂ) (r w : Rows)

noncomputable def value (a : Sparse.Poly) : ℂ :=
  aeval p (Sparse.ev a)

noncomputable def cost (i : ℕ) : ℂ :=
  (Residue.pressure (order i) : ℂ) * value p (w i)

def Fits : Prop :=
  ∀ k, 4 ≤ k → Even k → k ≤ 14 → -μ * value p (r k) = (Residue.pressure k : ℂ)

private theorem left_sum (h : Fits p μ r) (is : List ℕ) :
    -μ * value p (left r w is) = (is.map (cost p w)).sum := by
  induction is with
  | nil => simp [left, value, Sparse.ev]
  | cons i is ih =>
    have hi := h (order i) (by unfold order; omega)
      ⟨i % 6 + 2, by unfold order; omega⟩ (by unfold order; omega)
    change -μ * value p (Sparse.prod (r (order i)) (w i) ++ left r w is) =
      cost p w i + (is.map (cost p w)).sum
    simp only [cost, value, Sparse.ev_append, Sparse.ev_prod, map_add, map_mul] at ih hi ⊢
    rw [mul_add, ← mul_assoc, hi, ih]

private theorem right_sum (h : Fits p μ r) (is : List ℕ) :
    -μ * value p (right r w is) = (is.map (cost p w)).sum := by
  have h4 : -μ * value p (r 4) = 1 := by
    simpa only [show Residue.pressure 4 = 1 from rfl, Int.cast_one] using
      h 4 le_rfl ⟨2, rfl⟩ (by decide)
  induction is with
  | nil => simp [right, value, Sparse.ev]
  | cons i is ih =>
    change -μ * value p (Sparse.prod (Sparse.scale (Residue.pressure (order i))
      (r 4)) (w i) ++ right r w is) = cost p w i + (is.map (cost p w)).sum
    simp only [cost, value, Sparse.ev_append, Sparse.ev_prod, Sparse.ev_scale, map_add, map_mul,
      map_intCast] at ih h4 ⊢
    rw [mul_add, ← mul_assoc, mul_left_comm _ (Residue.pressure (order i) : ℂ), h4,
      mul_one, ih]

private theorem sum_eq (h : Fits p μ r) (g : Group) (hg : check r w g = true) :
    (g.1.map (cost p w)).sum = (g.2.map (cost p w)).sum := by
  have he := Sparse.ev_zero _ hg
  rw [Sparse.ev_append, Sparse.ev_scale, Int.cast_neg, Int.cast_one, neg_one_mul,
    ← sub_eq_add_neg, sub_eq_zero] at he
  rw [← left_sum p μ r w h, ← right_sum p μ r w h, value, value, he]

private theorem total_eq (h : Fits p μ r) (gs : List Group) (hg : ∀ g ∈ gs, check r w g = true) :
    ((gs.flatMap Prod.fst).map (cost p w)).sum = ((gs.flatMap Prod.snd).map (cost p w)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, List.sum_append,
      List.sum_append, sum_eq p μ r w h g (hg g (by simp)), ih (fun _ hi => hg _ (by simp [hi]))]

private theorem perm {l k : List ℕ} (h : sorted l = sorted k) : l.Perm k := by
  have hl : l.Perm (sorted l) := (List.perm_insertionSort _ l).symm
  rw [h] at hl
  exact hl.trans (List.perm_insertionSort _ k)

theorem Certificate.no_fit {r : Rows} (c : Certificate r) (p : Axis.Var → ℂ) (μ : ℂ) :
    ¬ Fits p μ r := by
  intro h
  obtain ⟨w,d,gs,hd,hw,hs,hg⟩ := c.verified
  have ht := (total_eq p μ r w h gs hg).trans ((perm hs).map (cost p w)).sum_eq
  rw [List.map_cons, List.sum_cons] at ht
  have h0 : cost p w 0 = 0 := by exact add_right_cancel (ht.symm.trans (zero_add _).symm)
  have h4 : value p (r 4) ≠ 0 := by
    intro hz
    have hv := h 4 le_rfl ⟨2,rfl⟩ (by decide)
    simp [hz, Residue.pressure] at hv
  have hm : cost p w 0 = (d : ℂ) * (value p (r 4) * value p (r 4)) := by
    simp [cost, hw, order, Residue.pressure, extra, value, Sparse.ev_scale, Sparse.ev_prod]
  rw [hm] at h0
  exact mul_ne_zero (Int.cast_ne_zero.mpr hd) (mul_ne_zero h4 h4) h0

theorem Certificate.no_through {r : Rows} (c : Certificate r) (p : Axis.Var → ℂ)
    (T : Walk.Blocks ℂ) (μ : ℂ)
    (hr : ∀ k, 4 ≤ k → Even k → k ≤ 14 → Walk.moment T k / 12 = value p (r k)) :
    ¬ Walk.Through 14 μ T := by
  intro h
  apply c.no_fit p μ
  intro k hl he hu
  rw [← hr k hl he hu, ← mul_div_assoc, h k (by omega) hu,
    ← Pressure.z_table_le_twenty k (by omega)]
  exact (by simpa using congrArg (fun y : ℚ => (y : ℂ)) (Pressure.z_cast k).symm)

end Turns.SpinCertSharp
