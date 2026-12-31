import Turns.ReversalNormCalcDigit
import Turns.ReversalNormCalcChecks

/-!
# Logarithmic derivative from the lifted determinant 1 − Q

The six variables are the signed rays. The neutral pair of rays 0 and 1
represents X, and each of the other letters denotes a sum of opposite rays.
Multiplication by a row accounts for one factor of Q in the geometric series.
-/

noncomputable section
namespace Turns.ReversalNorm
open MvPolynomial

def letter (m : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Poly :=
  let (a,c,d,v) := e
  C v * (X 0 + X 1)^a * (X 2 + X 3)^c * (X 4 + X 5)^d *
    (X 0 * X 1)^((m-(a+c+d))/2)

def Q (j : Fin 7) (m : ℕ) : Poly :=
  ((row j.val m).map (letter m)).sum

private theorem valid (j : Fin 7) (m : ℕ) (a c d v : ℕ)
    (h : (a,c,d,v) ∈ row j.val m) :
    1 ≤ m ∧ m ≤ 12 ∧ a+c+d+2*((m-(a+c+d))/2) = m := by
  have hs : m ≤ 12 := by
    by_contra! hle
    have hz : row j.val m = [] := by unfold row; split <;> first | rfl | omega
    simp [hz] at h
  have check : ∀ i : Fin 7, ∀ k : Fin 13, ∀ e ∈ row i.val k.val,
      let (x,y,z,_) := e
      1 ≤ k.val ∧ x+y+z+2*((k.val-(x+y+z))/2) = k.val := by decide +kernel
  have hh := check j ⟨m, by omega⟩ (a,c,d,v) h
  exact ⟨hh.1,hs,hh.2⟩

theorem Q_zero (j : Fin 7) (m : ℕ) (h : m = 0 ∨ 12 < m) : Q j m = 0 := by
  have hz : row j.val m = [] := by
    by_contra hf
    obtain ⟨⟨a,c,d,v⟩,hx⟩ := List.exists_mem_of_ne_nil _ hf
    have hm := valid j m a c d v hx
    omega
  simp [Q,hz]

private theorem sum_hom {α : Type} {p : α → Poly} {n : ℕ} {l : List α}
    (h : ∀ i ∈ l, (p i).IsHomogeneous n) : (l.map p).sum.IsHomogeneous n := by
  induction l with
  | nil => exact isHomogeneous_zero _ _ _
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

theorem Q_hom (j : Fin 7) (m : ℕ) : (Q j m).IsHomogeneous m := by
  apply sum_hom
  rintro ⟨a,c,d,v⟩ h
  have hw := (valid j m a c d v h).2.2
  have H := isHomogeneous_X ℕ (σ := Fin 6)
  have t := (((((H 0).add (H 1)).pow a).C_mul v).mul (((H 2).add (H 3)).pow c)).mul
      (((H 4).add (H 5)).pow d) |>.mul
        (((H 0).mul (H 1)).pow ((m-(a+c+d))/2))
  simpa only [letter, one_mul, hw, show (1:ℕ)+1=2 from rfl] using t

theorem eval_Q (j : Fin 7) (b m : ℕ) : eval (values b) (Q j m) = input j b m := by
  rw [Q, input, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,c,d,v⟩ _
  simp only [Function.comp_apply, letter, map_mul, map_pow, map_add, eval_X, eval_C]
  rfl

def window (j : Fin 7) : ℕ → ℕ → Poly
  | 0 => fun _ => 0
  | n+1 => fun k =>
    let g := window j n
    if k = 0 then C (n+1) * Q j (n+1) + ((List.range 12).map fun i => Q j (i+1)*g i).sum
    else g (k-1)

/-- Polynomial recurrence for the positive logarithmic derivative. -/
def ghosts (j : Fin 7) (n : ℕ) := window j n 0

theorem window_zero (j : Fin 7) {n k : ℕ} (h : n ≤ k) : window j n k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hk : k ≠ 0 := by omega
    simp only [window, hk, ↓reduceIte]
    exact ih (by omega)

theorem window_delay (j : Fin 7) (n k : ℕ) : window j n k = ghosts j (n-k) := by
  induction n generalizing k with
  | zero => rw [Nat.zero_sub]; rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simpa [window] using ih k

theorem hom_window (j : Fin 7) (n k : ℕ) : (window j n k).IsHomogeneous (n-k) := by
  induction n generalizing k with
  | zero => exact isHomogeneous_zero _ _ _
  | succ n ih =>
    cases k with
    | succ k => simpa [window] using ih k
    | zero =>
      simp only [window, ↓reduceIte, Nat.sub_zero]
      apply ((Q_hom j (n+1)).C_mul _).add
      apply sum_hom
      intro i _
      by_cases h : n ≤ i
      · rw [window_zero j h, mul_zero]
        exact isHomogeneous_zero _ _ _
      · have ht := (Q_hom j (i+1)).mul (ih i)
        rwa [show i+1+(n-i) = n+1 by omega] at ht

theorem eval_window (j : Fin 7) (b n k : ℕ) :
    eval (values b) (window j n k) = tab (input j b) n k := by
  induction n generalizing k with
  | zero => exact map_zero _
  | succ n ih =>
    cases k with
    | succ k => simpa [window,tab] using ih k
    | zero =>
      simp only [window, tab, ↓reduceIte, map_add, map_mul, eval_C, eval_Q,
        map_list_sum, List.map_map, Function.comp_def, ih]

theorem capacity (j : Fin 7) {n : ℕ} (hn : n ≤ 72) :
    eval (fun _ => 1) (ghosts j n) < 2 ^ width j := by
  have hv : values 0 = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  rw [← hv, ghosts, eval_window]
  have hc : ∀ i : Fin 7, ∀ k : Fin 73, tab (input i 0) k.val 0 < 2 ^ width i := by
    decide +kernel
  exact hc j ⟨n,Nat.lt_succ_of_le hn⟩

theorem ghostTable_eq (j : Fin 7) (n : ℕ) (hn : n ≤ 72) :
    ghostTable j n = -(expand (ghosts j n)).coeff 0 := by
  rw [packed_eq_table j n hn, ghosts, read_digit (hom_window j n 0) hn (capacity j hn),
    eval_window, packedGhost, Nat.sub_zero]

end Turns.ReversalNorm
