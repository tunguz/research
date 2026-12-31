import Turns.Identity
import Turns.Rational
import Turns.RationalTwist

/-!
# Rationality of the original multiplier

Specializing a single solution can change its multiplier. Instead, we specialize
two solutions at once, keeping a polynomial relation between their multipliers.
If the original multiplier were transcendental, two embeddings would give
multipliers whose difference squares to `-1`. This is impossible for their
rational specializations. In the algebraic case, we keep the minimal polynomial.
-/

namespace Turns.Rational

open Walk MvPolynomial

variable {F : Type*} [Field F] [CharZero F]

/-- A polynomial equation between a finite family's multipliers has a rational
solution. All the moment equations are retained during specialization. -/
theorem rational_point {ι : Type*} [Finite ι] (l : ι → F) (T : ι → Blocks F)
    (h : ∀ i, Matches Pressure.coeff (l i) (T i))
    (P : MvPolynomial ι ℚ) (hp : aeval l P = 0) : ∃ q : ι → ℚ, aeval q P = 0 := by
  let σ := ι × Option (State × State)
  let x : σ → F
    | (i, none) => l i
    | (i, some (u, v)) => T i u.1 v.1 u.2 v.2
  let L : ι → MvPolynomial σ ℚ := fun i => X (i, none)
  let Y : ι → Blocks (MvPolynomial σ ℚ) := fun i u v => Matrix.of fun a b =>
    X (i, some ((u, a), (v, b)))
  let eqn : Option (ι × ℕ) → MvPolynomial σ ℚ
    | none => aeval L P
    | some (i, n) => matchEquation Pressure.coeff (L i) (Y i) n
  have hx : ∀ j, aeval x (eqn j) = 0 := by
    rintro (_ | ⟨i, n⟩)
    · simpa only [eqn, comp_aeval_apply, L, aeval_X] using hp
    · have hY : mapBlocks (aeval x) (Y i) = T i := by
        funext u v
        ext a b
        simp only [mapBlocks, Y, Matrix.map_apply, Matrix.of_apply, aeval_X, x]
      apply (matches_iff_aeval _ _ _ x).mp _ n
      rw [hY, show aeval x (L i) = l i from aeval_X x (i, none)]
      exact h i
  obtain ⟨K, _, y, hy⟩ := Specialization.exists_numberField_of_rat eqn x hx
  have hq (i : ι) : ∃ q : ℚ, algebraMap ℚ K q = aeval y (L i) := by
    apply multiplier_numberField (T := mapBlocks (aeval y) (Y i))
    exact (matches_iff_aeval _ _ _ y).mpr fun n => hy (some (i, n))
  choose q hq using hq
  refine ⟨q, ?_⟩
  let φ := Algebra.ofId ℚ K
  rw [← map_eq_zero_iff φ φ.injective, comp_aeval_apply]
  have hL : (fun i => φ (q i)) = fun i => aeval y (L i) := funext hq
  rw [hL, ← comp_aeval_apply]
  exact hy none

/-- Rationality holds over any characteristic-zero field, even when the
individual matrix entries are transcendental. -/
theorem multiplier {l : F} {T : Blocks F} (h : Matches Pressure.coeff l T) :
    ∃ q : ℚ, algebraMap ℚ F q = l := by
  by_cases hl : IsAlgebraic ℚ l
  · let P : MvPolynomial Unit ℚ := Polynomial.aeval (X ()) (minpoly ℚ l)
    have hp : aeval (fun _ : Unit => l) P = 0 := by
      unfold P
      rw [← Polynomial.aeval_algHom_apply, aeval_X, minpoly.aeval]
    obtain ⟨q, hq⟩ := rational_point (fun _ : Unit => l) (fun _ => T) (fun _ => h) P hp
    unfold P at hq
    rw [← Polynomial.aeval_algHom_apply, aeval_X] at hq
    have hi := hl.isIntegral
    have he := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hq (minpoly.monic hi)
    exact minpoly.natDegree_eq_one_iff.mp (he ▸ (minpoly.natDegree_eq_one_iff.mpr ⟨q (), rfl⟩))
  · obtain ⟨L, _, _, f, g, hfg⟩ := twist l hl
    let a : Bool → F →ₐ[ℚ] L := fun b => if b then f else g
    let P : MvPolynomial Bool ℚ := (X true - X false)^2 + 1
    have hp : aeval (fun b => a b l) P = 0 := by
      simp only [P, map_add, map_pow, map_sub, aeval_X, map_one]
      exact hfg
    obtain ⟨q, hq⟩ := rational_point (fun b => a b l) (fun b => mapBlocks (a b) T)
      (fun b => h.map (a b)) P hp
    simp only [P, map_add, map_pow, map_sub, aeval_X, map_one] at hq
    exact False.elim ((show 0 < (q true - q false)^2 + 1 by positivity).ne' hq)

/-- The constant multiplying the actual constant-term log determinant is rational. -/
theorem identity_multiplier {l : ℂ} {T : Blocks ℂ} (h : IsingIdentity l T) :
    ∃ q : ℚ, algebraMap ℚ ℂ q = l := multiplier ((identity_iff l T).mp h)

end Turns.Rational
