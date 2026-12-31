import Turns.CentralizerCube
import Turns.CentralizerAxis
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # The trivial Klein four restriction

Lifts of the two axis permutations initially satisfy the relations of the
symmetric group only up to scalars. Normalizing the lifts and using the same
basis on both signs of an axis converts the turns to a cyclic pair of blocks.
-/

namespace Turns.Permutation

noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Ray := Cube.Ray

/-- A word which is trivial in the projective group. -/
def ScalarUnit (X : Mat) : Prop := ∃ c : ℂ, c ≠ 0 ∧ X = c • (1 : Mat)

/-- The relators for the cycle and a transposition, before choosing scalars. -/
structure Projective (H S : Mat) : Prop where
  cycle : ScalarUnit (H ^ 3)
  swap : ScalarUnit (S ^ 2)
  product : ScalarUnit ((S * H) ^ 2)

/-- Exact relations. The last identity uses the fact that the inverse of
the cycle is its square. -/
structure Normalized (H S : Mat) : Prop where
  cycle : H ^ 3 = 1
  swap : S * S = 1
  inverse : S * H * S = H ^ 2

private theorem normalizePower {X : Mat} {n : ℕ} (hn : 0 < n)
    (hX : ScalarUnit (X ^ n)) : ∃ r : ℂ, (r • X) ^ n = 1 := by
  obtain ⟨c, hc, h⟩ := hX
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hn
  exact ⟨r, by rw [smul_pow, hr, h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

private theorem adjustCycle {H S : Mat} {z : ℂ} (hH : H ^ 3 = 1)
    (hS : S * S = 1) (hz : (S * H) ^ 2 = z • (1 : Mat)) :
    Normalized (z • H) S := by
  have h23 : H * H ^ 2 = 1 := by rw [← pow_succ', hH]
  have he : S * H * S = z • H ^ 2 := by
    have h := congrArg (fun X : Mat => X * H ^ 2) hz
    simpa only [pow_two (S * H), mul_assoc, h23, mul_one, smul_mul_assoc, one_mul] using h
  have hcube : (S * H * S) ^ 3 = 1 := by
    have cancel (X : Mat) : S * (S * X) = X := by rw [← mul_assoc, hS, one_mul]
    have h : H * (H * (H * S)) = S := by
      rw [← mul_assoc H H, ← mul_assoc, ← pow_two, ← pow_succ, hH, one_mul]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, cancel, h, hS]
  have hz3 : z ^ 3 = 1 := by
    rw [he, smul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hH, one_pow] at hcube
    exact smul_left_injective ℂ (one_ne_zero : (1 : Mat) ≠ 0)
      (hcube.trans (one_smul ℂ (1 : Mat)).symm)
  refine ⟨by rw [smul_pow, hz3, one_smul, hH], hS, ?_⟩
  rw [mul_smul_comm, smul_mul_assoc, he, smul_smul, smul_pow, pow_two z]

/-- The rescaling removes all three projective factors simultaneously. -/
theorem normalize {H S : Mat} (h : Projective H S) :
    ∃ c d : ℂ, Normalized (c • H) (d • S) := by
  obtain ⟨a, ha⟩ := normalizePower (by decide) h.cycle
  obtain ⟨b, hb⟩ := normalizePower (by decide) h.swap
  obtain ⟨t, _, ht⟩ := h.product
  have hp : ((b • S) * (a • H)) ^ 2 = ((b * a) ^ 2 * t) • (1 : Mat) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_pow, ht, smul_smul]
  rw [pow_two] at hb
  exact ⟨(b * a) ^ 2 * t * a, b, by
    rw [← smul_smul]
    exact adjustCycle ha hb hp⟩

/-- After sign removal we may always choose the two positive rays. -/
def pair (B : Ray → Ray → Mat) (i j : Fin 3) := B (i, true) (j, true)

/-- Intertwining equations for the two generators on the three axes. -/
structure Covariant (A C : Mat) (B : Ray → Ray → Mat) (H S : Mat) : Prop where
  straightH : Commute H A
  reverseH : Commute H C
  straightS : Commute S A
  reverseS : Commute S C
  cycle : ∀ i j, i ≠ j → H * pair B i j = pair B (i + 1) (j + 1) * H
  swap : ∀ i j, i ≠ j → S * pair B i j = pair B (-i) (-j) * S

variable {A C H S : Mat} {B : Ray → Ray → Mat}

private theorem scale_intertwiner {R X Y : Mat} (c : ℂ)
    (h : R * X = Y * R) : (c • R) * X = Y * (c • R) := by
  rw [smul_mul_assoc, mul_smul_comm, h]

theorem Covariant.rescale (h : Covariant A C B H S) (c d : ℂ) :
    Covariant A C B (c • H) (d • S) :=
  ⟨scale_intertwiner c h.straightH.eq, scale_intertwiner c h.reverseH.eq,
    scale_intertwiner d h.straightS.eq, scale_intertwiner d h.reverseS.eq,
    fun i j hij => scale_intertwiner c (h.cycle i j hij),
    fun i j hij => scale_intertwiner d (h.swap i j hij)⟩

/-- Basis change on both rays of axis i. -/
def basis (H : Mat) (i : Fin 3) := H ^ i.val

theorem basis_inv (hH : H ^ 3 = 1) (i : Fin 3) : basis H (-i) * basis H i = 1 := by
  unfold basis
  rw [← pow_add]
  fin_cases i
  · exact pow_zero H
  · exact hH
  · exact hH

private theorem basis_next (hH : H ^ 3 = 1) (i : Fin 3) :
    basis H (i + 1) = basis H i * H := by
  unfold basis
  rw [← pow_succ]
  fin_cases i
  · rfl
  · rfl
  · exact (pow_zero H).trans hH.symm

private theorem basis_prev (hH : H ^ 3 = 1) (i : Fin 3) :
    basis H (i - 1) = basis H i * H ^ 2 := by
  have h : ∀ k : Fin 3, k - 1 = k + 1 + 1 := by decide
  rw [h, basis_next hH, basis_next hH, mul_assoc, pow_two]

private theorem shift (h : Covariant A C B H S) (i j : Fin 3) (hj : 0 ≠ j) :
    basis H i * pair B 0 j = pair B i (i + j) * basis H i := by
  fin_cases i
  · change H ^ 0 * _ = pair B 0 (0 + j) * H ^ 0
    rw [zero_add, pow_zero, mul_one, one_mul]
  · change H ^ 1 * _ = pair B 1 (1 + j) * H ^ 1
    rw [pow_one, add_comm 1 j]
    exact h.cycle 0 j hj
  · change H ^ 2 * _ = pair B 2 (2 + j) * H ^ 2
    have h1 : (0 : Fin 3) + 1 ≠ j + 1 := fun e => hj (add_right_cancel e)
    have h2 : ∀ k : Fin 3, 2 + k = k + 1 + 1 := by decide
    rw [pow_two, mul_assoc, h.cycle 0 j hj, ← mul_assoc, h.cycle _ _ h1,
      mul_assoc, h2]
    rfl

/-- Entries of the transition matrix after changing the basis at each ray.
The inverse matrices are recorded explicitly, without inverting any block. -/
def changed (P Q : Fin 3 → Mat) (B : Ray → Ray → Mat) (u v : Ray) :=
  Q u.1 * B u v * P v.1

/-- The half-turn subgroup acts trivially on all perpendicular turns. -/
def SignFree (B : Ray → Ray → Mat) : Prop :=
  ∀ (i j : Fin 3), i ≠ j → ∀ s t : Bool, B (i, s) (j, t) = pair B i j

private theorem moved (hB : SignFree B) (h : Covariant A C B H S)
    (hH : H ^ 3 = 1) (i j : Fin 3) (hj : 0 ≠ j) (s t : Bool) (X : Mat)
    (hX : basis H (i + j) = basis H i * X) :
    changed (basis H) (fun k => basis H (-k)) B (i, s) (i + j, t) = pair B 0 j * X := by
  have hij : i ≠ i + j := by
    intro e
    exact hj (add_left_cancel ((add_zero i).trans e))
  change basis H (-i) * B (i, s) (i + j, t) * basis H (i + j) = _
  rw [hX, hB _ _ hij, ← mul_assoc, mul_assoc (basis H (-i)), ← shift h i j hj,
    ← mul_assoc, basis_inv hH, one_mul]

/-- Both cyclic orders, with the opposite order conjugated by S. -/
theorem cyclic (hB : SignFree B) (h : Covariant A C B H S) (hn : Normalized H S)
    (i : Fin 3) (s t : Bool) :
    changed (basis H) (fun k => basis H (-k)) B (i, s) (i + 1, t) = pair B 0 1 * H ∧
    changed (basis H) (fun k => basis H (-k)) B (i, s) (i - 1, t) =
      S * (pair B 0 1 * H) * S := by
  refine ⟨moved hB h hn.cycle i 1 (by decide) s t H (basis_next hn.cycle i), ?_⟩
  have hs : S * pair B 0 1 = pair B 0 2 * S := h.swap 0 1 (by decide)
  rw [← mul_assoc S, hs, mul_assoc (pair B 0 2), mul_assoc (pair B 0 2),
    hn.inverse]
  have hp := basis_prev hn.cycle i
  rw [sub_eq_add_neg] at hp ⊢
  exact moved hB h hn.cycle i 2 (by decide) s t (H ^ 2) hp

/-- The eigenbasis form of a nonscalar transposition. -/
def D : Mat := !![1, 0; 0, -1]

/-- Conjugation by the transposition changes only the two off-diagonal signs. -/
theorem opposite_entries (M : Mat) :
    D * M * D = !![M 0 0, -M 0 1; -M 1 0, M 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- A nonscalar two-by-two matrix admits a vector independent of its image.
It suffices to try the two standard basis vectors and their sum. -/
private theorem cyclicVector {S : Mat} (hn : ¬ ∃ c : ℂ, S = c • (1 : Mat)) :
    ∃ x y : ℂ, x * (S 1 0 * x + S 1 1 * y) - y * (S 0 0 * x + S 0 1 * y) ≠ 0 := by
  by_contra! h
  have h₁ : S 1 0 = 0 := by simpa using h 1 0
  have h₂ : S 0 1 = 0 := by simpa using h 0 1
  have h₃ : S 1 1 = S 0 0 := by simpa [h₁, h₂, sub_eq_zero] using h 1 1
  apply hn
  refine ⟨S 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h₃]

/-- For a cyclic vector v the eigenvectors v+Sv and v−Sv form a basis. -/
theorem diagonalize (S : Mat) (hs : S * S = 1) (hn : ¬ ∃ c : ℂ, S = c • (1 : Mat)) :
    ∃ P Q : Mat, P * Q = 1 ∧ Q * P = 1 ∧ Q * S * P = D := by
  obtain ⟨x, y, hxy⟩ := cyclicVector hn
  let V : Mat := !![x, x; y, y]
  let P := V + S * V * D
  have hD : D * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hp : S * P = P * D := by
    dsimp [P]
    rw [mul_add, add_mul, ← mul_assoc S, ← mul_assoc S, hs, one_mul,
      mul_assoc (S * V), hD, mul_one, add_comm]
  have hdet : P.det = (-2 : ℂ) *
      (x * (S 1 0 * x + S 1 1 * y) - y * (S 0 0 * x + S 0 1 * y)) := by
    simp [P, V, D, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hu : IsUnit P.det := by
    rw [hdet, isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) hxy
  refine ⟨P, P⁻¹, P.mul_nonsing_inv hu, P.nonsing_inv_mul hu, ?_⟩
  rw [mul_assoc, hp, ← mul_assoc, P.nonsing_inv_mul hu, one_mul]

/-- A valid change of basis on the six rays with common straight/reversal
blocks A', C' and common turns M, N in the two cyclic directions. -/
structure Gauge (A C : Mat) (B : Ray → Ray → Mat) (P Q : Fin 3 → Mat)
    (A' C' M N : Mat) : Prop where
  left : ∀ i, Q i * P i = 1
  right : ∀ i, P i * Q i = 1
  straight : ∀ i, Q i * A * P i = A'
  reverse : ∀ i, Q i * C * P i = C'
  next : ∀ i s t, changed P Q B (i, s) (i + 1, t) = M
  prev : ∀ i s t, changed P Q B (i, s) (i - 1, t) = N

/-- The two outcomes. In the uniform case the original A and C are retained.
In the second case both are diagonal and exactly the off-diagonal entries of
the turn block change sign in the opposite cyclic direction. -/
def Reduced (A C : Mat) (B : Ray → Ray → Mat) : Prop :=
  (∃ P Q M, Gauge A C B P Q A C M M) ∨
  (∃ P Q, ∃ A' C' M : Mat, A'.IsDiag ∧ C'.IsDiag ∧ Gauge A C B P Q A' C' M (D * M * D))

/-- The same two outcomes in entries, for the scalar polynomial calculations. -/
theorem Reduced.entries (h : Reduced A C B) :
    (∃ P Q M, Gauge A C B P Q A C M M) ∨
    (∃ P Q, ∃ a b c d x u v y : ℂ, Gauge A C B P Q !![a, 0; 0, b] !![c, 0; 0, d]
      !![x, u; v, y] !![x, -u; -v, y]) := by
  rcases h with h | ⟨P, Q, A', C', M, hA, hC, g⟩
  · exact Or.inl h
  have diag (X : Mat) (hx : X.IsDiag) : !![X 0 0, 0; 0, X 1 1] = X := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hx (by decide)).symm
    · exact (hx (by decide)).symm
    · rfl
  have full : !![M 0 0, M 0 1; M 1 0, M 1 1] = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine Or.inr ⟨P, Q, A' 0 0, A' 1 1, C' 0 0, C' 1 1, M 0 0, M 0 1, M 1 0, M 1 1, ?_⟩
  rw [diag A' hA, diag C' hC, full, ← opposite_entries]
  exact g

/-- A block commuting with the diagonal transposition is diagonal. -/
theorem diag_of_commute {X : Mat} (h : Commute D X) : X.IsDiag := by
  have h01 := congrArg (fun T : Mat => T 0 1) h.eq
  have h10 := congrArg (fun T : Mat => T 1 0) h.eq
  simp only [D, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have h₁ : X 0 1 = 0 := neg_eq_self.mp (by simpa using h01.symm)
  have h₂ : X 1 0 = 0 := neg_eq_self.mp (by simpa using h10)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h₁ | exact h₂ | exact (hij rfl).elim

private theorem fixed {X : Mat} (hH : H ^ 3 = 1) (h : Commute H X) (i : Fin 3) :
    basis H (-i) * X * basis H i = X := by
  have hc : Commute (basis H (-i)) X := h.pow_left _
  rw [hc.eq, mul_assoc, basis_inv hH, mul_one]

theorem axis_gauge (hB : SignFree B) (h : Covariant A C B H S) (hn : Normalized H S) :
    Gauge A C B (basis H) (fun i => basis H (-i))
      A C (pair B 0 1 * H) (S * (pair B 0 1 * H) * S) where
  left := basis_inv hn.cycle
  right i := by simpa only [neg_neg] using basis_inv hn.cycle (-i)
  straight := fixed hn.cycle h.straightH
  reverse := fixed hn.cycle h.reverseH
  next i s t := (cyclic hB h hn i s t).1
  prev i s t := (cyclic hB h hn i s t).2

private theorem Gauge.conjugate {P Q : Fin 3 → Mat} {A' C' M N U V : Mat}
    (g : Gauge A C B P Q A' C' M N) (h : U * V = 1) (h' : V * U = 1) :
    Gauge A C B (fun i => P i * U) (fun i => V * Q i)
      (V * A' * U) (V * C' * U) (V * M * U) (V * N * U) where
  left i := by rw [← mul_assoc, mul_assoc V, g.left, mul_one, h']
  right i := by rw [← mul_assoc, mul_assoc (P i), h, mul_one, g.right]
  straight i := by rw [← g.straight i]; simp only [mul_assoc]
  reverse i := by rw [← g.reverse i]; simp only [mul_assoc]
  next i s t := by rw [← g.next i s t]; simp only [changed, mul_assoc]
  prev i s t := by rw [← g.prev i s t]; simp only [changed, mul_assoc]

private theorem conjugate_mul {U V : Mat} (h : U * V = 1) (X Y : Mat) :
    (V * X * U) * (V * Y * U) = V * (X * Y) * U := by
  rw [mul_assoc, ← mul_assoc U, ← mul_assoc U, h, one_mul]
  simp only [mul_assoc]

private theorem conjugate_diag {U V X : Mat} (h : U * V = 1) (hd : V * S * U = D)
    (hc : Commute S X) : (V * X * U).IsDiag := by
  apply diag_of_commute
  rw [← hd]
  show _ * _ = _ * _
  rw [conjugate_mul h, conjugate_mul h, hc.eq]

/-- Classification from the projective relations and the symmetry equations. -/
theorem reduce (hB : SignFree B) (h : Covariant A C B H S) (hp : Projective H S) :
    Reduced A C B := by
  obtain ⟨c, d, hn⟩ := normalize hp
  have hc := h.rescale c d
  have g := axis_gauge hB hc hn
  by_cases hs : ∃ x : ℂ, d • S = x • (1 : Mat)
  · obtain ⟨x, hx⟩ := hs
    have he (M : Mat) : (d • S) * M * (d • S) = M := by
      have hm : (d • S) * M = M * (d • S) := by
        rw [hx, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      rw [hm, mul_assoc, hn.swap, mul_one]
    rw [he] at g
    exact Or.inl ⟨_, _, _, g⟩
  obtain ⟨U, V, huv, hvu, hd⟩ := diagonalize _ hn.swap hs
  have g' := g.conjugate huv hvu
  have he (M : Mat) : V * ((d • S) * M * (d • S)) * U = D * (V * M * U) * D := by
    rw [← hd, conjugate_mul huv, conjugate_mul huv]
  rw [he] at g'
  exact Or.inr ⟨_, _, _, _, _, conjugate_diag huv hd hc.straightS,
    conjugate_diag huv hd hc.reverseS, g'⟩

open Matrix
open scoped MatrixGroups

/-- Axis cycle fixing the cyclic order. -/
def cycle : Equiv.Perm (Fin 3) := Equiv.addRight 1

/-- Axis transposition fixing axis zero. -/
def swap : Equiv.Perm (Fin 3) := Equiv.neg _

private theorem scalar_of_mk {R : Matˣ} (h : ProjGenLinGroup.mk R = 1) :
    ScalarUnit (R : Mat) := by
  exact Centralizer.mk_iff.mp (h.trans ProjGenLinGroup.mk_one.symm)

/-- Relators in S₃ become scalar matrices in any choice of projective lifts. -/
theorem projective_of_lifts {f : Equiv.Perm (Fin 3) →* PGL(2, ℂ)} {H S : Matˣ}
    (hH : ProjGenLinGroup.mk H = f cycle) (hS : ProjGenLinGroup.mk S = f swap) :
    Projective H S := by
  have hc : cycle ^ 3 = 1 := by decide +kernel
  have hs : swap ^ 2 = 1 := by decide +kernel
  have hp : (swap * cycle) ^ 2 = 1 := by decide +kernel
  constructor
  · rw [← Units.val_pow_eq_pow_val]
    apply scalar_of_mk
    rw [map_pow, hH, ← map_pow, hc, map_one]
  · rw [← Units.val_pow_eq_pow_val]
    apply scalar_of_mk
    rw [map_pow, hS, ← map_pow, hs, map_one]
  · rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
    apply scalar_of_mk
    rw [map_pow, map_mul, hS, hH, ← map_mul, ← map_pow, hp, map_one]

/-- Killing the half-turn subgroup makes both signs immaterial, independently.
Only the identity representative of the trivial class is used. -/
theorem signFree_of_trivial
    (h : ∀ g : Cube.G, Cube.axes g = 1 → Centralizer.ActsOn A C B g 1) :
    SignFree B := by
  intro i j hij s t
  obtain ⟨g, hg, hu, hv⟩ := Cube.rotate_signs hij s t true true
  simpa only [hu, hv, Units.val_one, one_mul, mul_one, pair] using
    (h g hg).turn (i, s) (j, t) hij

private theorem axes_turn (hB : SignFree B) {g : Cube.G} {R : Matˣ}
    (h : Centralizer.ActsOn A C B g R) (i j : Fin 3) (hij : i ≠ j) :
    (R : Mat) * pair B i j = pair B (Cube.axes g i) (Cube.axes g j) * (R : Mat) := by
  have hv (u v : Ray) (huv : u.1 ≠ v.1) : B u v = pair B u.1 v.1 := by
    exact hB _ _ huv u.2 v.2
  have ht := h.turn (i, true) (j, true) hij
  rw [hv (Cube.rotate g _) (Cube.rotate g _) ((Cube.axes g).injective.ne hij),
    Cube.rotate_fst, Cube.rotate_fst] at ht
  exact ht

/-- An axis-permutation action is gauge equivalent to either uniform turns
or the two cyclic blocks with opposite off-diagonal signs. -/
theorem reduced_of_factor {f : Equiv.Perm (Fin 3) →* PGL(2, ℂ)}
    (h : ∀ (g : Cube.G) (R : Matˣ), ProjGenLinGroup.mk R = f (Cube.axes g) →
      Centralizer.ActsOn A C B g R) : Reduced A C B := by
  have hB : SignFree B := signFree_of_trivial (A := A) (C := C)
    fun g hg => h g 1 (by rw [hg, map_one, map_one])
  obtain ⟨H, hH⟩ := ProjGenLinGroup.mk_surjective (f cycle)
  obtain ⟨S, hS⟩ := ProjGenLinGroup.mk_surjective (f swap)
  have hr := h (Cube.liftAxes cycle) H (by rw [Cube.axes_lift, hH])
  have hs := h (Cube.liftAxes swap) S (by rw [Cube.axes_lift, hS])
  apply reduce hB _ (projective_of_lifts hH hS)
  refine ⟨hr.straight, hr.reverse, hs.straight, hs.reverse, ?_, ?_⟩
  · intro i j hij
    have hc (k : Fin 3) : cycle k = k + 1 := rfl
    simpa only [Cube.axes_lift, hc] using axes_turn hB hr i j hij
  · intro i j hij
    have hn (k : Fin 3) : swap k = -k := rfl
    simpa only [Cube.axes_lift, hn] using axes_turn hB hs i j hij

/-- One implementing matrix per rotation suffices. Either the blocks have
a faithful projective common action or they have one of the two gauges above.
The initially given choices of implementing matrices need not compose. -/
theorem faithful_or_reduced
    (hlocal : ∀ g : Cube.G, ∃ R : Matˣ, Centralizer.ActsOn A C B g R) :
    (∃ ρ : Cube.G →* PGL(2, ℂ), Function.Injective ρ ∧
      ∀ (g : Cube.G) (R : Matˣ), ProjGenLinGroup.mk R = ρ g →
        Centralizer.ActsOn A C B g R) ∨ Reduced A C B := by
  obtain ⟨ρ, hρ⟩ := Centralizer.projective_turns hlocal
  rcases Cube.hom_dichotomy ρ with hinj | ⟨f, hf, _⟩
  · exact Or.inl ⟨ρ, hinj, hρ⟩
  · rw [hf] at hρ
    exact Or.inr (reduced_of_factor (f := f) hρ)

end
end Turns.Permutation
