import Turns.SeedWalk
import Turns.SeedBalance

/-! # Scalar paths and the full triangular seed

The full walk matrix has two diagonal scalar channels. The upper-right
entries can occur on open walks, but a closed walk cannot use them.
We verify the agreement with the scalar path lists before extracting
the constant term.
-/

noncomputable section

namespace Turns.Seed

/-- The signed-axis convention used by the walk matrix, in scalar ray order. -/
def rayEquiv : Ray ≃ Walk.Ray where
  toFun u := (⟨u.val / 2, by omega⟩, decide (u.val % 2 = 0))
  invFun u := ⟨2 * u.1.val + (if u.2 then 0 else 1), by split <;> omega⟩
  left_inv := by intro u; decide +revert
  right_inv := by intro u; decide +revert

def siteVec (p : Site) : Walk.Site := ![p.1, p.2.1, p.2.2]

theorem siteVec_move (u : Ray) (p : Site) :
    siteVec (move u p) = siteVec p + Walk.step (rayEquiv u) := by
  funext j
  fin_cases u <;> fin_cases j <;>
    simp [siteVec, move, Walk.step, rayEquiv, sub_eq_add_neg]

theorem siteVec_zero (p : Site) : siteVec p = 0 ↔ p = (0,0,0) := by
  constructor
  · intro h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  · rintro rfl
    funext j
    fin_cases j <;> rfl

/-- The off-diagonal channel has bit mask 2752199. -/
def seedBlocks (u v : Walk.Ray) : Walk.Mat ℤ :=
  let i := rayEquiv.symm u
  let j := rayEquiv.symm v
  !![if allowed sBits i j then 1 else 0,
     if i.val / 2 ≠ j.val / 2 ∧ allowed 2752199 i j then 1 else 0;
     0, if allowed qBits i j then 1 else 0]

theorem seed_straight (u : Walk.Ray) : seedBlocks u u = 1 := by
  obtain ⟨u, s⟩ := u
  ext a b
  fin_cases u <;> cases s <;> fin_cases a <;> fin_cases b <;> decide

theorem seed_reversal (u : Walk.Ray) : seedBlocks u (Walk.rev u) = 0 := by
  obtain ⟨u, s⟩ := u
  ext a b
  fin_cases u <;> cases s <;> fin_cases a <;> fin_cases b <;> decide

private def poly (l : List Site) : Walk.Laurent ℤ :=
  (l.map (fun p => AddMonoidAlgebra.single (siteVec p) (1 : ℤ))).sum

private theorem poly_zero (l : List Site) :
    (poly l).coeff 0 = (l.count (0,0,0) : ℤ) := by
  induction l with
  | nil => simp [poly]
  | cons p l ih =>
    change (AddMonoidAlgebra.single (siteVec p) (1 : ℤ) + poly l).coeff 0 = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, List.count_cons]
    simp [Finsupp.single_apply, siteVec_zero, add_comm]

private theorem poly_move (u : Ray) (l : List Site) :
    poly (l.map (move u)) =
      poly l * AddMonoidAlgebra.single (Walk.step (rayEquiv u)) 1 := by
  unfold poly
  rw [List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, AddMonoidAlgebra.single_mul_single, siteVec_move]

private theorem poly_filter (l : List Ray) (f : Ray → List Site) (p : Ray → Bool) :
    poly ((l.filter p).flatMap f) =
      (l.map (fun u => if p u then poly (f u) else 0)).sum := by
  induction l with
  | nil => simp [poly]
  | cons u l ih =>
    cases h : p u <;> simp [h, poly] at ih ⊢ <;> simp [ih]

private theorem poly_succ (bits : ℕ) (i : Ray) (n : ℕ) (v : Ray) :
    poly (paths bits i (n+1) v) =
      ∑ u : Ray, poly (paths bits i n u) *
        AddMonoidAlgebra.single (Walk.step (rayEquiv u))
          (if allowed bits u v then 1 else 0) := by
  have h : Finset.univ = ([0,1,2,3,4,5] : List Ray).toFinset := by decide
  rw [paths, incoming, poly_filter, h, List.sum_toFinset _ (by decide)]
  congr 1
  apply List.map_congr_left
  intro u _
  cases allowed bits u v <;> simp [poly_move]

/-- No walk can switch from channel one back to channel zero. -/
theorem seed_lower (i v : Walk.Ray) (n : ℕ) :
    (Walk.symbol seedBlocks ^ n) (i, 1) (v, 0) = 0 := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro u _
    rw [Fin.sum_univ_two, ih, zero_mul, zero_add]
    change _ * AddMonoidAlgebra.single (Walk.step u) (0 : ℤ) = 0
    simp

private def channel (a : Fin 2) : ℕ := if a = 0 then sBits else qBits

private theorem seed_diag (u v : Ray) (a : Fin 2) :
    seedBlocks (rayEquiv u) (rayEquiv v) a a =
      if allowed (channel a) u v then 1 else 0 := by
  fin_cases a <;> simp [seedBlocks, channel]

private theorem diag_step (i v : Ray) (a : Fin 2) (n : ℕ) :
    (Walk.symbol seedBlocks ^ (n+1)) (rayEquiv i, a) (rayEquiv v, a) =
      ∑ u : Ray, (Walk.symbol seedBlocks ^ n) (rayEquiv i, a) (rayEquiv u, a) *
        AddMonoidAlgebra.single (Walk.step (rayEquiv u))
          (if allowed (channel a) u v then 1 else 0) := by
  rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, ← rayEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.sum_univ_two, ← seed_diag]
  have hz : seedBlocks (rayEquiv u) (rayEquiv v) 1 0 = 0 := rfl
  have h := seed_lower (rayEquiv i) (rayEquiv u) n
  unfold Walk.symbol at h
  fin_cases a <;> simp [Walk.symbol, hz, h]

private theorem diag_poly (i v : Ray) (a : Fin 2) (n : ℕ) :
    (Walk.symbol seedBlocks ^ n) (rayEquiv i, a) (rayEquiv v, a) =
      poly (paths (channel a) i n v) := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, paths]
    have h : siteVec (0,0,0) = 0 := (siteVec_zero _).2 rfl
    by_cases he : i = v <;> simp [he, poly, h, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [diag_step, poly_succ]
    exact Finset.sum_congr rfl fun u _ => by rw [ih]

private theorem trace_channel (bits n : ℕ) :
    (∑ i : Ray, ((poly (paths bits i n i)).coeff 0)) = (trace bits n : ℤ) := by
  simp [poly_zero, trace, Fin.sum_univ_succ, add_assoc]

theorem seed_moment (n : ℕ) :
    Walk.moment seedBlocks n = (trace sBits n : ℤ) + (trace qBits n : ℤ) := by
  unfold Walk.moment Matrix.trace
  rw [Walk.coeff_at_sum, Fintype.sum_prod_type, ← rayEquiv.sum_comp]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, diag_poly, Finset.sum_add_distrib,
    trace_channel]
  rfl

private def scalarSymbol (bits : ℕ) : Matrix Ray Ray (Walk.Laurent ℤ) :=
  Matrix.of fun i j => AddMonoidAlgebra.single (Walk.step (rayEquiv i))
    (if allowed bits i j then 1 else 0)

private theorem scalar_symbol_paths (bits : ℕ) (n : ℕ) (i j : Ray) :
    (scalarSymbol bits ^ n) i j = poly (paths bits i n j) := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, paths]
    have h : siteVec (0,0,0) = 0 := (siteVec_zero _).2 rfl
    by_cases he : i = j <;> simp [he, poly, h, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, poly_succ]
    exact Finset.sum_congr rfl fun u _ => by rw [ih]; rfl

/-- Opposite rays have equal numbers of returns as starting states. -/
theorem trace_positive (bits n : ℕ) (hn : 0 < n) :
    trace bits n = 2 * ((paths bits 0 n 0).count (0,0,0) +
      (paths bits 2 n 2).count (0,0,0) + (paths bits 4 n 4).count (0,0,0)) := by
  have h (a : Fin 3) : ∑ i, Walk.step (rayEquiv i) a *
      (((scalarSymbol bits ^ n) i i).coeff 0) = 0 := by
    exact balance (fun i => Walk.step (rayEquiv i))
      (Matrix.of fun i j => if allowed bits i j then 1 else 0) a n hn
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [scalar_symbol_paths, poly_zero, Fin.sum_univ_succ] at h0 h1 h2
  simp [Walk.step, rayEquiv] at h0 h1 h2
  simp only [trace]
  omega

end Turns.Seed
