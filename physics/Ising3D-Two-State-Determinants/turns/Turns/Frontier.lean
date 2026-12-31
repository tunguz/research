import Turns.Results
import Turns.AxisTheorem
import Turns.AxisTriangular

/-!
# What remains for the common-action exclusion

The left side of `common_finite_iff` is a single cutoff valid simultaneously
for all multipliers and all gauge-related transition blocks. The right side
contains only the three residual families. The uniform and cyclic problems
use number fields and the original rational multiplier. The spinor problem
can also be discharged by the two inputs in `common_of_certificates`.
-/

namespace Turns
open Walk

/-- The actual finite exclusion for scalar layers with matching invariants. -/
theorem Axis.triangular18 {s : ℚ} (hs : s = 1 ∨ s = -1)
    (a μ : ℂ) (L M : Axis.Layer) (T : Blocks ℂ) (ht : ∀ r q, T r q 1 0 = 0)
    (hu : ∀ r q, L.channel a s r q = T r q 0 0 • (1 : Mat ℂ))
    (hv : ∀ r q, M.channel a s r q = T r q 1 1 • (1 : Mat ℂ))
    (he : L.assignment a = M.assignment a) : ¬ Through 18 μ T :=
  (Axis.exact18 .uniform s hs).walk_triangular a μ L M T ht hu hv he

def UniformOver (q : ℚ) : Prop :=
  ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
    ∃ A C M : Mat K, Matches Pressure.coeff (algebraMap ℚ K q) (rule A C fun _ _ => M)

def CyclicOver (q : ℚ) : Prop :=
  ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
    ∃ p : Fin 7 → K, p 6 ≠ 0 ∧
      Matches Pressure.coeff (algebraMap ℚ K q) (CyclicDescent.model p)

theorem uniform_over_iff (q : ℚ) : UniformOver q ↔ Uniform (algebraMap ℚ ℂ q) := by
  constructor
  · rintro ⟨K, _, A, C, M, h⟩
    let φ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).comp K.val
    have hf := h.map φ
    rw [map_rule, φ.commutes] at hf
    exact ⟨A.map φ, C.map φ, M.map φ, (identity_iff _ _).mpr hf⟩
  · rintro ⟨A, C, M, h⟩
    obtain ⟨K,hK,φ,hq,hf⟩ := ((identity_iff _ _).mp h).specialize
    rw [map_rule, hq] at hf
    exact ⟨K,hK,A.map φ,C.map φ,M.map φ,hf⟩

theorem cyclic_over_iff (q : ℚ) : CyclicOver q ↔ CyclicCase (algebraMap ℚ ℂ q) := by
  constructor
  · rintro ⟨K, _, p, hp, h⟩
    let φ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).comp K.val
    have hf := h.map φ
    have he : mapBlocks φ (CyclicDescent.model p) = CyclicDescent.model (φ ∘ p) := by
      funext u v
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [CyclicDescent.model, mapBlocks, rule, cyclicTurns, Matrix.map_apply] <;>
        split_ifs <;> simp
    rw [he, φ.commutes] at hf
    exact ⟨φ ∘ p, (map_ne_zero_iff φ φ.injective).mpr hp,
      (identity_iff _ _).mpr hf⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨r,_,hr,hK⟩ := CyclicDescent.descent hp h
    obtain rfl := (algebraMap ℚ ℂ).injective hr
    exact hK

def CommonFinite : Prop :=
  ∃ N : ℕ, ∀ (μ : ℂ) (T : Blocks ℂ) (P : Ray → (Mat ℂ)ˣ),
    Cube.CommonAction (gauge P T) → ¬ Through N μ T

/-- The remaining obligations are necessary and sufficient. All three
are formulated only at nonzero rational multipliers. -/
theorem common_finite_iff :
    CommonFinite ↔ ∀ q : ℚ, q ≠ 0 →
      ¬ UniformOver q ∧ ¬ SpinCase (algebraMap ℚ ℂ q) ∧ ¬ CyclicOver q := by
  constructor
  · rintro ⟨N, hn⟩ q _
    rw [uniform_over_iff, cyclic_over_iff]
    have h : ¬ (Uniform (algebraMap ℚ ℂ q) ∨ SpinCase (algebraMap ℚ ℂ q) ∨
        CyclicCase (algebraMap ℚ ℂ q)) := by
      intro h
      obtain ⟨T,⟨P,hP⟩,hi⟩ := (common_iff _).mpr h
      exact hn _ T P hP ((through_iff _ _ _).mpr (fun k _ => congrArg (PowerSeries.coeff k) hi))
    exact not_or.mp h |>.imp_right not_or.mp
  · intro h
    obtain ⟨N, _, hN⟩ := Rational.finite_jet
    refine ⟨N, ?_⟩
    intro μ T P hP ht
    obtain ⟨hi, q, _, rfl⟩ := hN μ T ht
    obtain ⟨hu,hs,hc⟩ := h q (fun he => hi.nonzero (by rw [he, map_zero]))
    rcases (common_iff _).mp ⟨T,⟨P,hP⟩,hi⟩ with h | h | h
    · exact hu ((uniform_over_iff q).mpr h)
    · exact hs h
    · exact hc ((cyclic_over_iff q).mpr h)

/-- Sufficient inputs for a simultaneous finite exclusion. No claim of an
effective bound on the cutoff is made here. -/
theorem common_of_certificates {S : ℕ → SpinRank.Poly}
    (hr : SpinRank.Ranks14 S) (hm : SpinRank.HigherMoments 14 S)
    (hu : ∀ q : ℚ, q ≠ 0 → ¬ UniformOver q)
    (hc : ∀ q : ℚ, q ≠ 0 → ¬ CyclicOver q) : CommonFinite := by
  refine common_finite_iff.mpr (fun q hq => ⟨hu q hq, ?_, hc q hq⟩)
  rintro ⟨a,m,n,d,_,h⟩
  exact SpinRank.no_walk14 hr (hm.realizes a m n d) _ ((identity_iff _ _).mp h)

end Turns
