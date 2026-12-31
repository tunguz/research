import Turns.WalkTrace
import Turns.SpinPauli
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # Removing the antisymmetric coefficient in reciprocal spinor turns

The parameter matrix acts on the basis `(1, q)` at each ray. A change of basis
rotates the two parameters `(β, e)`. On the complex null cone, all nonzero
dilates lie in the same orbit, so continuous trace functions take the value
at the origin. This avoids any continuity assumption on a square root.
-/

noncomputable section
namespace Turns.Reciprocal

open Complex

/-- Every complex rotation has a square root in the rotation group. -/
theorem halfAngle {u v : ℂ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ r s : ℂ, r ^ 2 + s ^ 2 = 1 ∧ r ^ 2 - s ^ 2 = u ∧ 2 * r * s = v := by
  let r := ((1 + u) / 2) ^ (2⁻¹ : ℂ)
  let s := ((1 - u) / 2) ^ (2⁻¹ : ℂ)
  have hr : r ^ 2 = (1 + u) / 2 := cpow_ofNat_inv_pow _ 2
  have hs : s ^ 2 = (1 - u) / 2 := cpow_ofNat_inv_pow _ 2
  have hsq : (2 * r * s) ^ 2 = v ^ 2 := by
    rw [mul_pow, mul_pow, hr, hs]
    linear_combination -h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨r, s, by rw [hr, hs]; ring, by rw [hr, hs]; ring, hpos⟩
  · exact ⟨r, -s, by rw [neg_sq, hr, hs]; ring, by rw [neg_sq, hr, hs]; ring,
      by rw [mul_neg, hneg, neg_neg]⟩

/-- Rotation of the coefficients is induced by a ray-wise gauge. -/
def GaugeInvariant (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ β e r s : ℂ, r ^ 2 + s ^ 2 = 1 →
    F ((r ^ 2 - s ^ 2) * β - 2 * r * s * e) (2 * r * s * β + (r ^ 2 - s ^ 2) * e) =
      F β e

theorem GaugeInvariant.rotate {F : ℂ → ℂ → ℂ} (hf : GaugeInvariant F)
    (β e : ℂ) {u v : ℂ} (h : u ^ 2 + v ^ 2 = 1) :
    F (u * β - v * e) (v * β + u * e) = F β e := by
  obtain ⟨r, s, hrs, rfl, rfl⟩ := halfAngle h
  exact hf β e r s hrs

/-- On the null cone every nonzero dilation is a rotation. -/
theorem GaugeInvariant.dilate {F : ℂ → ℂ → ℂ} (hf : GaugeInvariant F)
    {β e t : ℂ} (h : β ^ 2 + e ^ 2 = 0) (ht : t ≠ 0) :
    F (t * β) (t * e) = F β e := by
  by_cases hb : β = 0
  · subst β
    have he : e = 0 := by simpa using h
    simp [he]
  let p := e / β
  have hp : p ^ 2 = -1 := by
    dsimp [p]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hb)]
    linear_combination h
  have he : e = p * β := (div_mul_cancel₀ e hb).symm
  let u := (t + t⁻¹) / 2
  let v := p * ((t - t⁻¹) / 2)
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    rw [mul_pow, hp]
    field_simp
    ring
  rw [← hf.rotate β e huv]
  congr 1
  · rw [he]
    dsimp [u, v]
    linear_combination (t - t⁻¹) / 2 * β * hp
  · rw [he]
    dsimp [u, v]
    ring

/-- Reduction of every continuous invariant, including the null cone. -/
theorem GaugeInvariant.reduce {F : ℂ → ℂ → ℂ} (hf : GaugeInvariant F)
    (hc : ∀ β e : ℂ, Continuous (fun t : ℂ => F (t * β) (t * e)))
    {β e w : ℂ} (hw : w ^ 2 = β ^ 2 + e ^ 2) : F w 0 = F β e := by
  by_cases hn : w = 0
  · subst w
    have h : β ^ 2 + e ^ 2 = 0 := by simpa using hw.symm
    have eq : Set.EqOn (fun t : ℂ => F (t * β) (t * e)) (fun _ => F β e) {0}ᶜ :=
      fun _ ht => hf.dilate h ht
    simpa using (eq.closure (hc β e) continuous_const ((dense_compl_singleton (0 : ℂ)) 0))
  have hu : (β / w) ^ 2 + (-e / w) ^ 2 = 1 := by
    rw [div_pow, div_pow, neg_sq, ← add_div, ← hw, div_self (pow_ne_zero _ hn)]
  have hx : β / w * β - -e / w * e = w := by
    field_simp
    linear_combination -hw
  have hy : -e / w * β + β / w * e = 0 := by ring
  simpa only [hx, hy] using hf.rotate β e hu

namespace Gauge

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

/-- Rotation on the coefficient space. -/
def R (r s : ℂ) : Block := !![r, -s; s, r]

/-- Parameters for the perpendicular block in the bases `(1, qᵤ)`, `(1, qᵥ)`. -/
def M (α β e : ℂ) : Block := !![α + β, -e; e, β - α]

theorem rotate_params (α β e r s : ℂ) (hrs : r ^ 2 + s ^ 2 = 1) :
    R r s * M α β e * R r s =
      M α ((r ^ 2 - s ^ 2) * β - 2 * r * s * e)
        (2 * r * s * β + (r ^ 2 - s ^ 2) * e) := by
  calc
    _ = M ((r ^ 2 + s ^ 2) * α) ((r ^ 2 - s ^ 2) * β - 2 * r * s * e)
          (2 * r * s * β + (r ^ 2 - s ^ 2) * e) := by
      simp [R, M]
      repeat' constructor
      all_goals ring
    _ = _ := by rw [hrs, one_mul]

/-- Ray-wise change of basis. -/
def S (r s : ℂ) (U : Block) : Block := r • (1 : Block) + s • U

theorem S_inv (r s : ℂ) (U : Block) (hrs : r ^ 2 + s ^ 2 = 1) (hu : U * U = -1) :
    S r s U * S r (-s) U = 1 := by
  calc
    _ = (r ^ 2 + s ^ 2) • (1 : Block) := by
      simp only [S, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hu]
      module
    _ = _ := by rw [hrs, one_smul]

/-- Bilinear evaluation of a coefficient matrix at two rays. -/
def eval (U V A : Block) : Block :=
  A 0 0 • (1 : Block) + A 0 1 • V + A 1 0 • U + A 1 1 • (U * V)

/-- As `qᵤ qᵥ = -q_{u × v}` at a right angle, this recovers the original turn. -/
theorem eval_original (U V : Block) (b c e : ℂ) :
    eval U V (M ((b + c) / 2) ((b - c) / 2) e) =
      b • (1 : Block) - c • (U * V) + e • (U - V) := by
  simp [eval, M]
  module

theorem eval_conjugate (r s : ℂ) (U V A : Block)
    (hu : U * U = -1) (hv : V * V = -1) :
    S r s U * eval U V A * S r (-s) V = eval U V (R r s * A * R r s) := by
  have h₁ : U * (U * V) = -V := by rw [← mul_assoc, hu, neg_one_mul]
  have h₂ : U * V * V = -U := by rw [mul_assoc, hv, mul_neg_one]
  simp only [S, eval, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    hu, hv, h₁, h₂, neg_mul]
  simp only [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply]
  module

theorem inv_S (r s : ℂ) (U : Block) (hrs : r ^ 2 + s ^ 2 = 1) (hu : U * U = -1) :
    S r (-s) U * S r s U = 1 := by
  simpa using S_inv r (-s) U (by rw [neg_sq, hrs]) hu

variable {ι : Type*} [DecidableEq ι]

/-- Straight steps have weight `a`, reversals vanish, and all remaining
turns use the same coefficient matrix. -/
def step (q : ι → Block) (rev : ι → ι) (a α β e : ℂ) (u v : ι) : Block :=
  if v = u then a • (1 : Block) else if v = rev u then 0 else eval (q u) (q v) (M α β e)

theorem step_conjugate (q : ι → Block) (hq : ∀ u, q u * q u = -1) (rev : ι → ι)
    (a α β e r s : ℂ) (hrs : r ^ 2 + s ^ 2 = 1) (u v : ι) :
    step q rev a α ((r ^ 2 - s ^ 2) * β - 2 * r * s * e)
      (2 * r * s * β + (r ^ 2 - s ^ 2) * e) u v =
      S r s (q u) * step q rev a α β e u v * S r (-s) (q v) := by
  unfold step
  split_ifs with hu hv
  · subst v
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, S_inv r s _ hrs (hq u)]
  · rw [mul_zero, zero_mul]
  · rw [eval_conjugate r s _ _ _ (hq u) (hq v), rotate_params α β e r s hrs]

/-- Ordered product from `u` along the given intermediate rays to `v`.
Taking `v = u` includes the closing transition. -/
def walk (T : ι → ι → Block) (u v : ι) : List ι → Block
  | [] => T u v
  | w :: rest => T u w * walk T w v rest

theorem walk_conjugate (q : ι → Block) (hq : ∀ u, q u * q u = -1) (rev : ι → ι)
    (a α β e r s : ℂ) (hrs : r ^ 2 + s ^ 2 = 1) (u v : ι) (rays : List ι) :
    walk (step q rev a α ((r ^ 2 - s ^ 2) * β - 2 * r * s * e)
      (2 * r * s * β + (r ^ 2 - s ^ 2) * e)) u v rays =
      S r s (q u) * walk (step q rev a α β e) u v rays * S r (-s) (q v) := by
  induction rays generalizing u with
  | nil => exact step_conjugate q hq rev a α β e r s hrs u v
  | cons w rest ih =>
    rw [walk, walk, step_conjugate q hq rev a α β e r s hrs, ih,
      mul_assoc (_ * _), ← mul_assoc (S r (-s) (q w)), ← mul_assoc (S r (-s) (q w)),
      inv_S r s _ hrs (hq w), one_mul]
    simp only [mul_assoc]

theorem trace_invariant (q : ι → Block) (hq : ∀ u, q u * q u = -1) (rev : ι → ι)
    (a α : ℂ) (u : ι) (rays : List ι) :
    GaugeInvariant (fun β e => (walk (step q rev a α β e) u u rays).trace) := by
  intro β e r s hrs
  dsimp only
  rw [walk_conjugate q hq rev a α β e r s hrs, Matrix.trace_mul_cycle,
    inv_S r s _ hrs (hq u), one_mul]

theorem walk_continuous (q : ι → Block) (rev : ι → ι)
    (a α β e : ℂ) (u v : ι) (rays : List ι) :
    Continuous (fun t : ℂ => walk (step q rev a α (t * β) (t * e)) u v rays) := by
  have hc (i j : ι) : Continuous (fun t : ℂ => step q rev a α (t * β) (t * e) i j) := by
    unfold step
    split_ifs <;> try exact continuous_const
    simp only [eval, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  induction rays generalizing u with
  | nil => exact hc u v
  | cons w rest ih => exact (hc u w).mul (ih w)

/-- Simultaneous reduction for all closed trace products. The same `w` works
for every word and length, including when the original turn is singular. -/
theorem trace_reduce (q : ι → Block) (hq : ∀ u, q u * q u = -1) (rev : ι → ι)
    (a α β e w : ℂ) (hw : w ^ 2 = β ^ 2 + e ^ 2) (u : ι) (rays : List ι) :
    (walk (step q rev a α w 0) u u rays).trace =
      (walk (step q rev a α β e) u u rays).trace := by
  apply (trace_invariant q hq rev a α u rays).reduce _ hw
  intro b c
  exact (walk_continuous q rev a α b c u u rays).matrix_trace

/-- The reciprocal family in its original coordinates, after suppressing reversals. -/
def reciprocal (q : ι → Block) (rev : ι → ι) (a b c e : ℂ) (u v : ι) : Block :=
  if v = u then a • (1 : Block) else if v = rev u then 0 else
    b • (1 : Block) - c • (q u * q v) + e • (q u - q v)

theorem reciprocal_eq (q : ι → Block) (rev : ι → ι) (a b c e : ℂ) :
    reciprocal q rev a b c e = step q rev a ((b + c) / 2) ((b - c) / 2) e := by
  funext u v
  rw [step, eval_original]
  rfl

/-- Eliminate `e` with a single choice of new turn weights, preserving every
cyclic trace. Hence any finite sum over a prescribed set of closed walks
is unchanged, regardless of the displacement constraint. -/
theorem eliminate_e (q : ι → Block) (hq : ∀ u, q u * q u = -1) (rev : ι → ι)
    (a b c e : ℂ) :
    ∃ b' c' : ℂ, b' + c' = b + c ∧ (b' - c') ^ 2 = (b - c) ^ 2 + 4 * e ^ 2 ∧
      ∀ (u : ι) (rays : List ι),
        (walk (reciprocal q rev a b' c' 0) u u rays).trace =
          (walk (reciprocal q rev a b c e) u u rays).trace := by
  let α := (b + c) / 2
  let β := (b - c) / 2
  let w := (β ^ 2 + e ^ 2) ^ (2⁻¹ : ℂ)
  have hw : w ^ 2 = β ^ 2 + e ^ 2 := cpow_ofNat_inv_pow _ 2
  refine ⟨α + w, α - w, by dsimp [α]; ring, ?_, ?_⟩
  · dsimp [β] at hw
    linear_combination 4 * hw
  · intro u rays
    rw [reciprocal_eq, reciprocal_eq,
      show (α + w + (α - w)) / 2 = α by ring,
      show (α + w - (α - w)) / 2 = w by ring]
    exact trace_reduce q hq rev a α β e w hw u rays

open Turns.Walk

private theorem step_inj : Function.Injective Turns.Walk.step := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hu := congrFun h i
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp_all [Turns.Walk.step]
  · cases b <;> simp [Turns.Walk.step, hij] at hu

private theorem step_rev (u : Ray) : Turns.Walk.step (rev u) = -Turns.Walk.step u := by
  ext j
  rcases u with ⟨i,b⟩
  cases b <;> simp [Turns.Walk.step, rev] <;> split <;> simp

private theorem walks_one (T : Blocks ℂ) (i j : State) (p : Site) :
    walks T 1 i j p = if Turns.Walk.step i.1 = p then T i.1 j.1 i.2 j.2 else 0 := by
  rw [walks]
  simp only [walks, ite_and]
  rw [Finset.sum_eq_single j]
  · simp [neg_add_eq_zero, eq_comm, mul_ite]
  · intro k _ hk
    simp [hk]
  · simp

/-- The degree-two moment depends only on the reversal block. -/
theorem moment_two (T : Blocks ℂ) (d : ℂ) (hd : ∀ u, T u (rev u) = d • (1 : Mat ℂ)) :
    moment T 2 = 12 * d ^ 2 := by
  have hs (i : State) : walks T 2 i i 0 = d ^ 2 := by
    rw [walks]
    simp only [walks_one, add_zero, ← step_rev, step_inj.eq_iff]
    rw [Finset.sum_eq_single (rev i.1, i.2)]
    · have hr : rev (rev i.1) = i.1 := by simp [rev]
      have h' := hd (rev i.1)
      rw [hr] at h'
      simp [hd, h', pow_two]
    · rintro ⟨u, k⟩ _ hk
      by_cases hu : u = rev i.1
      · subst u
        simp [hd, show i.2 ≠ k by intro h; apply hk; simp [h]]
      · simp [hu]
    · simp
  rw [moment_walks]
  simp [hs, State, Ray, Fintype.card_prod]

/-- In the six-ray representation, `q u = i σ ⋅ u`. -/
def q (u : Ray) : Block := -Turns.Spin.U u

theorem q_sq (u : Ray) : q u * q u = -1 := by
  simp [q, Turns.Spin.U_sq]

/-- Original family with a possibly nonzero reversal block. -/
def full (a b c d e : ℂ) : Blocks ℂ :=
  fun u v => if v = rev u then d • (1 : Block) else reciprocal q rev a b c e u v

theorem full_zero (a b c e : ℂ) : full a b c 0 e = reciprocal q rev a b c e := by
  funext u v
  have h : rev u ≠ u := by rcases u with ⟨i, t⟩; simp [rev]
  by_cases hv : v = rev u
  · subst v
    simp [full, reciprocal, h]
  · simp [full, hv]

/-- Scaled logarithmic pressure at degree two from all six initial directions. -/
theorem quadratic (a b c d e l : ℂ) :
    -l * moment (full a b c d e) 2 / 2 = -6 * l * d ^ 2 := by
  rw [moment_two (full a b c d e) d (by intro u; simp [full])]
  ring

/-- After matching a zero quadratic coefficient with nonzero multiplier,
both the reversal and the antisymmetric coefficient may be suppressed. -/
theorem eliminate_de (a b c d e l : ℂ) (hl : l ≠ 0)
    (h₂ : -l * moment (full a b c d e) 2 / 2 = 0) :
    d = 0 ∧ ∃ b' c' : ℂ, ∀ (u : Ray) (rays : List Ray),
      (walk (full a b' c' 0 0) u u rays).trace =
        (walk (full a b c d e) u u rays).trace := by
  rw [quadratic] at h₂
  have hd := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp h₂).resolve_left (mul_ne_zero (by norm_num) hl))
  subst d
  obtain ⟨b', c', _, _, heq⟩ := eliminate_e q q_sq rev a b c e
  exact ⟨rfl, b', c', by simpa only [full_zero] using heq⟩


/-- Matrix collecting the two internal indices of the Laurent walk coefficient. -/
def kernel (T : Blocks ℂ) (n : ℕ) (u v : Ray) (p : Site) : Block :=
  Matrix.of fun i j => walks T n (u,i) (v,j) p

theorem kernel_one (T : Blocks ℂ) (u v : Ray) (p : Site) :
    kernel T 1 u v p = if Turns.Walk.step u = p then T u v else 0 := by
  ext i j
  simp only [kernel, Matrix.of_apply, walks_one]
  split <;> rfl

theorem kernel_succ (T : Blocks ℂ) (n : ℕ) (u v : Ray) (p : Site) :
    kernel T (n+1) u v p =
      ∑ w : Ray, T u w * kernel T n w v (-Turns.Walk.step u + p) := by
  ext i j
  simp only [kernel, Matrix.of_apply, walks, Matrix.sum_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type]

theorem kernel_trace_congr (T U : Blocks ℂ) (n : ℕ) (u v : Ray) (p : Site) (A B : Block)
    (h : ∀ rays : List Ray, (A * walk T u v rays).trace = (B * walk U u v rays).trace) :
    (A * kernel T (n+1) u v p).trace = (B * kernel U (n+1) u v p).trace := by
  induction n generalizing p u A B with
  | zero =>
    rw [kernel_one, kernel_one]
    split
    · exact h []
    · simp
  | succ n ih =>
    rw [kernel_succ, kernel_succ, Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← mul_assoc, ← mul_assoc]
    apply ih
    intro rays
    simpa only [walk, mul_assoc] using h (w :: rays)

theorem moment_eq_kernel (T : Blocks ℂ) (n : ℕ) :
    moment T n = ∑ u : Ray, (kernel T n u u 0).trace := by
  rw [moment_walks, Fintype.sum_prod_type]
  rfl

/-- Agreement on cyclic trace products implies agreement of all positive
Laurent moments, with no cutoff or finite-coordinate encoding. -/
theorem moment_congr (T U : Blocks ℂ)
    (h : ∀ u rays, (walk T u u rays).trace = (walk U u u rays).trace) (n : ℕ) :
    moment T (n+1) = moment U (n+1) := by
  rw [moment_eq_kernel, moment_eq_kernel]
  apply Finset.sum_congr rfl
  intro u _
  simpa only [one_mul] using
    kernel_trace_congr T U n u u 0 1 1 (by simpa only [one_mul] using h u)

/-- A single reduction to three weights preserves the whole positive-degree
Laurent moment sequence. -/
theorem eliminate_moment (a b c d e l : ℂ) (hl : l ≠ 0)
    (h₂ : -l * moment (full a b c d e) 2 / 2 = 0) :
    d = 0 ∧ ∃ b' c' : ℂ, ∀ n : ℕ,
      moment (full a b' c' 0 0) (n+1) = moment (full a b c d e) (n+1) := by
  obtain ⟨hd, b', c', heq⟩ := eliminate_de a b c d e l hl h₂
  exact ⟨hd, b', c', moment_congr _ _ heq⟩

end Gauge

end Turns.Reciprocal
