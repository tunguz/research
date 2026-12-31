import Ising.PaperII.Results.Definitions.Model
import Magnetization.Extraction

/-! The LLQS torus quotient `Bpoly` is the unnormalized polynomial `P_n`. -/
open IsingGalois Polynomial
noncomputable section
namespace Magnetization

def M (y : ℝ) : ℝ := if y = 0 then 1 else spontaneousMag y

/-- Parametrize finite couplings K ≥ 0 by y = exp(-4K). -/
def response (h : ℝ) : ℝ :=
  sSup ((fun y => magnetization y h - spontaneousMag y) '' Set.Ioc (0:ℝ) 1)

def column (n : ℕ) (y : ℝ) : ℕ := ⌊(n : ℝ) * y / (1 - y)⌋₊
def node (n k : ℕ) : ℝ := (k : ℝ) / (n + k)
def central (n : ℕ) : ℝ := ((2*n).choose n : ℝ) / 2
def multiplicity (n k : ℕ) : ℝ := ((n+k-1).choose k : ℝ)
def ordinary (n k : ℕ) : ℝ := ((Bpoly n).coeff k : ℚ)
def entry (n k : ℕ) : ℝ := ordinary n k / (central n * multiplicity n k)
def row (n : ℕ) : ℝ[X] :=
  (1 - X)^n * ((central n)⁻¹ • (Bpoly n).map (algebraMap ℚ ℝ))

theorem central_pos (n : ℕ) : 0 < central n :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by norm_num)

theorem multiplicity_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < multiplicity n k :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem eval_row (n : ℕ) (y : ℝ) :
    (row n).eval y = (1-y)^n * Bval n y / central n := by
  rw [row, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_smul, smul_eq_mul,
    Bval, aeval_def, eval_map]
  ring

theorem extract_row {n : ℕ} (hn : 0 < n) (k : ℕ) :
    extract n k (row n) = entry n k := by
  rw [row, extract_cancel hn, AddMonoidAlgebra.coeff_smul_apply, coeff_map, smul_eq_mul, eq_ratCast,
    entry, ordinary, multiplicity]
  ring

theorem entry_formula (n k : ℕ) :
    entry n k = 2 * ((Bpoly n).coeff k : ℝ) /
      (((2*n).choose n : ℝ) * ((n+k-1).choose k : ℝ)) := by
  unfold entry ordinary central multiplicity
  ring

theorem node_mem {n : ℕ} (hn : 0 < n) (k : ℕ) : node n k ∈ Set.Ico (0:ℝ) 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold node
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem column_node {n : ℕ} (hn : 0 < n) (k : ℕ) : column n (node n k) = k := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < 1 - (k:ℝ)/(n+k) := sub_pos.mpr (node_mem hn k).2
  have he : (n:ℝ) * node n k / (1 - node n k) = (k:ℝ) := by
    unfold node
    rw [div_eq_iff hq.ne']
    field_simp
    ring
  rw [column, he, Nat.floor_natCast]

theorem rounding {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) :
    0 ≤ y - node n (column n y) ∧ y - node n (column n y) < 1 / n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < 1 - y := sub_pos.mpr hy.2
  let k := column n y
  have hlo : (k:ℝ) * (1-y) ≤ n * y :=
    (le_div_iff₀ hq).mp (Nat.floor_le (by have := hy.1; positivity))
  have hhi : (n:ℝ) * y < ((k:ℝ) + 1) * (1-y) :=
    (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
  have hnk : 0 < (n:ℝ) + k := by positivity
  change 0 ≤ y - (k:ℝ)/(n+k) ∧ y - (k:ℝ)/(n+k) < 1/n
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hnk).2 (by linarith))
  · calc
      _ < 1 / ((n:ℝ) + k) := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hnk]
        linarith [hy.1]
      _ ≤ _ := one_div_le_one_div_of_le hp (by simp)

theorem column_high {n : ℕ} (hn : 0 < n) {y : ℝ} (h : 3/4 < y) (hy : y < 1) :
    2*n < column n y := by
  have hq := sub_pos.mpr hy
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : 3*n ≤ column n y := by
    apply Nat.le_floor
    rw [le_div_iff₀ hq]
    push_cast
    nlinarith
  omega

theorem column_coupling (n : ℕ) {K : ℝ} (hK : 0 < K) :
    column n (Real.exp (-4*K)) = ⌊(n:ℝ) / (Real.exp (4*K) - 1)⌋₊ := by
  have h : 1 < Real.exp (4*K) := Real.one_lt_exp_iff.mpr (by positivity)
  unfold column
  rw [neg_mul, Real.exp_neg]
  congr 1
  rw [div_eq_div_iff (sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ h))) (sub_pos.mpr h).ne']
  field_simp

end Magnetization
