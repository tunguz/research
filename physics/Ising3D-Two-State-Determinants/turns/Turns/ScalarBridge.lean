import Turns.Scalar
import Turns.CyclicWalk
import Turns.CubeSites

/-!
# Scalar return counts and the Laurent trace

This links the enumeration in `Turns.Scalar` to the power-series
identity for the actual cubic pressure. For two diagonal scalar layers
we count walks separately, fixing the first ray by symmetry.
-/

noncomputable section
namespace Turns.Scalar
open Matrix

/-- Two nonbacktracking layers, with straight entries a, b and turn entries x, y. -/
def diagonalRule (a b x y : ℂ) : Walk.Blocks ℂ :=
  Walk.rule !![a, 0; 0, b] 0 (fun _ _ => !![x, 0; 0, y])

private def transition (b y : ℂ) (u v : Walk.Ray) : ℂ :=
  if u = v then b else if Walk.rev u = v then 0 else y

private def Layer (T : Walk.Blocks ℂ) (i : Fin 2) (b y : ℂ) : Prop :=
  ∀ u v j, T u v j i = if j = i then transition b y u v else 0

private theorem layer_zero (a b x y : ℂ) : Layer (diagonalRule a b x y) 0 a x := by
  intro u v j
  fin_cases j <;> simp [diagonalRule, Walk.rule, transition] <;> split_ifs <;> rfl

private theorem layer_one (a b x y : ℂ) : Layer (diagonalRule a b x y) 1 b y := by
  intro u v j
  fin_cases j <;> simp [diagonalRule, Walk.rule, transition] <;> split_ifs <;> rfl

/-- Extend at the right end. The displacement of the last factor is
that of its source ray. -/
private theorem walks_right (T : Walk.Blocks ℂ) (n : ℕ) (i j : Walk.State) (d : Walk.Site) :
    Walk.walks T (n+1) i j d =
      ∑ k : Walk.State, Walk.walks T n i k (d - Walk.step k.1) * T k.1 j.1 k.2 j.2 := by
  rw [← Walk.walks_eq, pow_succ, Matrix.mul_apply, Walk.coeff_at_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Walk.walks_eq]
  simp only [Walk.symbol, Matrix.of_apply, AddMonoidAlgebra.coeff_mul_single_apply]
  rfl

private theorem walks_layer {T : Walk.Blocks ℂ} {i : Fin 2} {b y : ℂ}
    (h : Layer T i b y) (k : ℕ) (v : Walk.Ray) (d : Walk.Site) :
    Walk.walks T (k+1) ((0, true), i) (v, i) d =
      ∑ u : Walk.Ray, Walk.walks T k ((0, true), i) (u, i) (d - Walk.step u) *
        transition b y u v := by
  rw [walks_right, Fintype.sum_prod_type]
  unfold Layer at h
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sum_rays (f : Walk.Ray → ℂ) : ∑ u, f u =
    f (0, true) + f (0, false) + (f (1, true) + f (1, false)) +
    (f (2, true) + f (2, false)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]

/-! ## Rooting the trace at a fixed ray -/

private theorem uniform_rotate (A C B : Walk.Mat ℂ) (g : Cube.G) (n : ℕ)
    (u v : Walk.Ray) (l m : Fin 2) (p : Walk.Site) :
    Walk.walks (Walk.rule A C (fun _ _ => B)) n
      (Cube.rayPerm g u, l) (Cube.rayPerm g v, m) (Cube.sitePerm g p) =
    Walk.walks (Walk.rule A C (fun _ _ => B)) n (u, l) (v, m) p := by
  induction n generalizing u l p with
  | zero =>
    simp only [Walk.walks, Prod.mk.injEq, Equiv.apply_eq_iff_eq,
      AddEquiv.map_eq_zero_iff]
  | succ n ih =>
    rw [Walk.walks, Walk.walks, Cube.step_rayPerm, ← map_neg, ← map_add]
    symm
    refine Fintype.sum_equiv ((Cube.rayPerm g).prodCongr (Equiv.refl (Fin 2))) _ _ ?_
    rintro ⟨w, r⟩
    have hr : Walk.rev (Cube.rayPerm g u) = Cube.rayPerm g (Walk.rev u) :=
      (Cube.rotate_rev g u).symm
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, ih, Walk.rule, hr,
      Equiv.apply_eq_iff_eq]

/-- Any choice of the initial ray gives the same rooted return weight for a
common turn block. The internal state label is kept fixed. -/
theorem fixed_ray (A C B : Walk.Mat ℂ) (n : ℕ) (u : Walk.Ray) (l : Fin 2) :
    Walk.walks (Walk.rule A C (fun _ _ => B)) n (u, l) (u, l) 0 =
    Walk.walks (Walk.rule A C (fun _ _ => B)) n ((0, true), l) ((0, true), l) 0 := by
  obtain ⟨g, ⟨hu, _⟩, _⟩ := Cube.rotate_existsUnique
    (u := (0, true)) (v := (1, true)) (u' := u) (v' := (u.1 + 1, true))
    (by decide) (by simp)
  simpa only [Cube.rayPerm_apply, hu, map_zero] using
    uniform_rotate A C B g n (0, true) (0, true) l l 0

/-- The uniform moment is six copies of the two rooted state contributions. -/
theorem moment_fixed_ray (A C B : Walk.Mat ℂ) (n : ℕ) :
    Walk.moment (Walk.rule A C (fun _ _ => B)) n =
      6 * (Walk.walks (Walk.rule A C (fun _ _ => B)) n ((0, true), 0) ((0, true), 0) 0 +
           Walk.walks (Walk.rule A C (fun _ _ => B)) n ((0, true), 1) ((0, true), 1) 0) := by
  rw [Walk.moment_walks, Fintype.sum_prod_type]
  simp only [fixed_ray, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Walk.Ray]

/-! ## Evaluating a row of the walk recursion -/

def displacement (s : State) : Walk.Site :=
  ![s.xp - (s.xm : ℤ), s.yp - (s.ym : ℤ), s.zp - (s.zm : ℤ)]

def value (b y : ℂ) (n : ℕ) (d : Walk.Site) (l : List State) : ℂ :=
  (l.map fun s => if displacement s = d then b ^ s.straight * y ^ (n - s.straight) else 0).sum

private theorem weighted_range_aux (b y : ℂ) (f : ℕ → ℕ) (j n : ℕ) :
    b^j * weighted b y ((List.range' j n).map f) =
      ((List.range' j n).map fun m => (f m : ℂ) * (b^m * y^(j + n - 1 - m))).sum := by
  induction n generalizing j with
  | zero => simp [weighted]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, weighted, List.length_map, List.length_range',
      List.map_cons, List.sum_cons, mul_add, ← mul_assoc (b^j) b, ← pow_succ, ih]
    rw [show j + (n+1) = j + 1 + n by omega, show j + 1 + n - 1 - j = n by omega]
    ring

private theorem weighted_range (b y : ℂ) (f : ℕ → ℕ) (n : ℕ) :
    weighted b y ((List.range (n+1)).map f) =
      ∑ m ∈ Finset.range (n+1), (f m : ℂ) * (b^m * y^(n-m)) := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simpa only [List.range_eq_range', pow_zero, one_mul, Nat.zero_add, Nat.add_sub_cancel]
    using weighted_range_aux b y f 0 (n+1)

private theorem returned_iff (m : ℕ) (s : State) :
    returned m s = true ↔ displacement s = 0 ∧ m = s.straight := by
  have hz : displacement s = 0 ↔ s.xp = s.xm ∧ s.yp = s.ym ∧ s.zp = s.zm := by
    constructor
    · intro h
      have h₀ := congrFun h 0
      have h₁ := congrFun h 1
      have h₂ := congrFun h 2
      simp [displacement, sub_eq_zero] at h₀ h₁ h₂
      exact ⟨h₀, h₁, h₂⟩
    · rintro ⟨hx, hy, hz⟩
      funext i
      fin_cases i <;> simp [displacement, hx, hy, hz]
  rw [hz]
  simp only [returned, Bool.and_eq_true, beq_iff_eq]
  grind

private theorem weighted_returns (b y : ℂ) (n : ℕ) (l : List State)
    (h : ∀ s ∈ l, s.straight ≤ n) :
    (∑ m ∈ Finset.range (n+1), ((l.filter (returned m)).length : ℂ) *
      (b^m * y^(n-m))) = value b y n 0 l := by
  induction l with
  | nil => simp [value]
  | cons s l ih =>
    have hs : s.straight ∈ Finset.range (n+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h s (by simp)))
    specialize ih (fun u hu => h u (List.mem_cons_of_mem s hu))
    have he (m : ℕ) :
        (((s :: l).filter (returned m)).length : ℂ) * (b^m * y^(n-m)) =
        (if displacement s = 0 ∧ m = s.straight then b^m * y^(n-m) else 0) +
        ((l.filter (returned m)).length : ℂ) * (b^m * y^(n-m)) := by
      simp only [List.filter_cons, returned_iff]
      split <;> simp [add_mul, add_comm]
    simp only [he, Finset.sum_add_distrib, ih, value, List.map_cons, List.sum_cons]
    by_cases hd : displacement s = 0
    · simp [hd, Finset.sum_ite_eq', hs]
    · simp [hd]

/-- The count row gives the sum over returns with multiplicities. -/
theorem rooted_eq (b y : ℂ) (k : ℕ) :
    rooted b y (k+1) = value b y (k+1) 0 (close (histories k)) := by
  rw [rooted, counts, Nat.add_sub_cancel, weighted_range]
  exact weighted_returns b y _ _ (close_bound k)

/-! ## Comparing the two recursions -/

private def ray : Ray → Walk.Ray
  | .xp => (0, true)
  | .xm => (0, false)
  | .yp => (1, true)
  | .ym => (1, false)
  | .zp => (2, true)
  | .zm => (2, false)

private def slot (w : Slots (List State)) : Walk.Ray → List State
  | (0, true) => w.xp
  | (0, false) => w.xm
  | (1, true) => w.yp
  | (1, false) => w.ym
  | (2, true) => w.zp
  | (2, false) => w.zm

private theorem displacement_move (s : State) (r : Ray) :
    displacement (move r s) = displacement s + Walk.step (ray r) := by
  funext i
  cases r <;> fin_cases i <;> norm_num [displacement, move, Walk.step, ray] <;> omega

private theorem value_move (b y : ℂ) (k : ℕ) (d : Walk.Site) (r : Ray) (l : List State) :
    value b y k d (l.map (move r)) = value b y k (d - Walk.step (ray r)) l := by
  unfold value
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_eq_map_iff.mpr
  intro s _
  have hs : (move r s).straight = s.straight := by cases r <;> rfl
  simp only [Function.comp_apply, displacement_move, hs, eq_sub_iff_add_eq]

private theorem value_append (b y : ℂ) (k : ℕ) (d : Walk.Site) (l t : List State) :
    value b y k d (l ++ t) = value b y k d l + value b y k d t := by
  simp only [value, List.map_append, List.sum_append]

private theorem value_mark (b y : ℂ) (k : ℕ) (d : Walk.Site) (l : List State) :
    value b y (k+1) d (l.map mark) = value b y k d l * b := by
  unfold value
  rw [List.map_map, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_eq_map_iff.mpr
  intro s _
  have h : displacement (mark s) = displacement s := rfl
  simp only [Function.comp_apply, h, show (mark s).straight = s.straight+1 from rfl,
    Nat.add_sub_add_right, pow_succ]
  split <;> ring

private theorem value_turn (b y : ℂ) (k : ℕ) (d : Walk.Site) (l : List State)
    (hl : ∀ s ∈ l, s.straight ≤ k) :
    value b y (k+1) d l = value b y k d l * y := by
  unfold value
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_eq_map_iff.mpr
  intro s hs
  have h := hl s hs
  rw [show k+1-s.straight = k-s.straight+1 by omega, pow_succ]
  split <;> ring

private theorem grow_value (b y : ℂ) (k : ℕ) (d : Walk.Site) (v : Walk.Ray) :
    value b y (k+1) d (slot (histories (k+1)) v) =
      ∑ u : Walk.Ray, value b y k (d - Walk.step v) (slot (histories k) u) *
        transition b y u v := by
  obtain ⟨a, c, e, f, g, h⟩ := histories_bound k
  have ha (p : Walk.Site) := value_turn b y k p _ a
  have hc (p : Walk.Site) := value_turn b y k p _ c
  have he (p : Walk.Site) := value_turn b y k p _ e
  have hf (p : Walk.Site) := value_turn b y k p _ f
  have hg (p : Walk.Site) := value_turn b y k p _ g
  have hh (p : Walk.Site) := value_turn b y k p _ h
  rw [sum_rays, histories]
  rcases v with ⟨i, s⟩
  fin_cases i <;> cases s <;>
    simp only [grow, slot, advance, value_move, ray, value_append, value_mark,
      ha, hc, he, hf, hg, hh] <;> simp [transition, Walk.rev] <;> ring

/-- A list in a slot includes its last step. The matrix product has
already chosen the last ray but has yet to move along it. -/
private theorem walks_slot {T : Walk.Blocks ℂ} {i : Fin 2} {b y : ℂ}
    (h : Layer T i b y) (k : ℕ) (d : Walk.Site) (v : Walk.Ray) :
    Walk.walks T k ((0, true), i) (v, i) (d - Walk.step v) =
      value b y k d (slot (histories k) v) := by
  induction k generalizing d v with
  | zero =>
    have h₀ : displacement ⟨1, 0, 0, 0, 0, 0, 0⟩ = Walk.step (0, true) := by
      funext j
      fin_cases j <;> norm_num [displacement, Walk.step]
    rcases v with ⟨j, s⟩
    fin_cases j <;> cases s <;>
      simp [Walk.walks, histories, slot, value, h₀, sub_eq_zero, eq_comm]
  | succ k ih =>
    rw [walks_layer h, grow_value]
    simp only [ih]

private theorem layer_rooted {T : Walk.Blocks ℂ} {i : Fin 2} {b y : ℂ}
    (h : Layer T i b y) (k : ℕ) :
    Walk.walks T (k+1) ((0, true), i) ((0, true), i) 0 = rooted b y (k+1) := by
  have e := walks_slot h (k+1) (Walk.step (0, true)) (0, true)
  rw [sub_self, histories] at e
  rw [rooted_eq, e]
  simp only [slot, grow, advance, value_move, ray, sub_self, close, List.append_assoc]

/-- The diagonal layers contribute independently to every positive moment. -/
theorem moment_diagonal (a b x y : ℂ) (k : ℕ) :
    Walk.moment (diagonalRule a b x y) (k+1) = 6 * (rooted a x (k+1) + rooted b y (k+1)) := by
  rw [diagonalRule, moment_fixed_ray]
  exact congrArg (6 * ·) (congrArg₂ (· + ·)
    (layer_rooted (layer_zero a b x y) k) (layer_rooted (layer_one a b x y) k))

/-- Straight-only paths starting on +x have first coordinate equal to
their length, so they cannot return in any positive degree. -/
private theorem straight_support {T : Walk.Blocks ℂ} {i : Fin 2} {b : ℂ}
    (h : Layer T i b 0) (k : ℕ) (d : Walk.Site) (hd : d 0 ≠ k) :
    Walk.walks T k ((0, true), i) ((0, true), i) d = 0 := by
  induction k generalizing d with
  | zero =>
    have hz : d ≠ 0 := by
      intro h
      subst d
      exact hd (by simp)
    simp [Walk.walks, hz]
  | succ k ih =>
    rw [walks_layer h]
    have hs : (d - Walk.step (0, true)) 0 ≠ k := by
      simp only [Pi.sub_apply, Walk.step, ↓reduceIte]
      omega
    simp only [transition, ite_self, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ih _ hs, zero_mul]

theorem rooted_zero_turn (a : ℂ) (k : ℕ) : rooted a 0 (k+1) = 0 := by
  rw [← layer_rooted (layer_zero a 0 0 0)]
  exact straight_support (layer_zero a 0 0 0) _ _ (by simp; omega)

/-! ## Exclusion at the scalar endpoint -/

/-- Use the physical coefficients of the reduced cubic pressure. -/
theorem no_scalar_pressure (μ b y : ℂ)
    (h : ∀ k : ℕ, -6 * μ * rooted b y (k+1) =
      algebraMap ℚ ℂ (((k:ℚ)+1) * Pressure.coeff (k+1))) : False := by
  have h₄ := h 3
  have h₆ := h 5
  have h₈ := h 7
  have h₁₀ := h 9
  norm_num [Pressure.coeff_four, Pressure.coeff_six, Pressure.coeff_eight, Pressure.coeff_ten]
    at h₄ h₆ h₈ h₁₀
  rw [← neg_mul, ← neg_mul] at h₄ h₆ h₈ h₁₀
  exact no_match μ b y h₄ h₆ h₈ h₁₀

/-- One inactive turn layer leaves precisely a scalar return problem. -/
theorem no_identity (μ a b y : ℂ) : ¬ Walk.IsingIdentity μ (diagonalRule a b 0 y) := by
  intro h
  apply no_scalar_pressure μ b y
  intro k
  have e := (Walk.identity_iff μ _).mp h k
  rw [moment_diagonal, rooted_zero_turn, zero_add] at e
  rw [← e]
  ring

/-- Two identical layers merely double the multiplier. -/
theorem no_identity_equal (μ a x : ℂ) : ¬ Walk.IsingIdentity μ (diagonalRule a a x x) := by
  intro h
  apply no_scalar_pressure (2 * μ) a x
  intro k
  have e := (Walk.identity_iff μ _).mp h k
  rw [moment_diagonal] at e
  rw [← e]
  ring

/-- The triangular endpoint in the signed cyclic family. The two
off-diagonal entries need only have product zero. -/
theorem no_cyclic_identity (μ a b u v y : ℂ) (huv : u * v = 0) :
    ¬ Walk.IsingIdentity μ
      (Walk.rule !![a, 0; 0, b] 0 (Walk.cyclicTurns !![0, u; v, y] !![0, -u; -v, y])) := by
  rw [CyclicWalk.identity_iff μ a b 0 u v y huv]
  exact no_identity μ a b y

end Turns.Scalar
