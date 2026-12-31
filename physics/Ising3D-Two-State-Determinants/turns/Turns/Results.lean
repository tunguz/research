import Turns.CubeTriangular
import Turns.CyclicDescent
import Turns.SpinReciprocal
import Turns.RationalJet
import Turns.LogDetCircuit
import Turns.LiftRank

/-!
# Consequences for the cubic pressure

No exclusion theorem from the earlier manuscript is assumed in the
reduction below. All three remaining objectives are explicit.
-/

noncomputable section
namespace Turns

open Walk

/-- The same cutoff measures finite agreement in both spinor conventions. -/
theorem fits_iff_through (T : Blocks ℂ) (μ : ℂ) (N : ℕ) :
    Reciprocal.Fits T μ N ↔ Through N μ T :=
  Reciprocal.fits_iff_moments T μ N

/-- Exact for the independent turns even if some transition blocks are singular. -/
theorem numberField_iff :
    (∃ (μ : ℂ) (A C : Mat ℂ) (B : Blocks ℂ), IsingIdentity μ (rule A C B)) ↔
      ∃ K : IntermediateField ℚ (AlgebraicClosure ℚ), NumberField K ∧
        ∃ (μ : K) (A C : Mat K) (B : Blocks K), Matches Pressure.coeff μ (rule A C B) := by
  simp only [identity_iff]
  exact exists_complex_iff_numberField Pressure.coeff

/-- This is the uniform-turn problem from the reversal paper. -/
def Uniform (μ : ℂ) : Prop := ∃ A C M, IsingIdentity μ (rule A C (fun _ _ => M))

/-- The reciprocal locus has been removed by the two-variable elimination. -/
def SpinCase (μ : ℂ) : Prop :=
  ∃ a m n d : ℂ, n ≠ 0 ∧ IsingIdentity μ (Spin.reduced a m n d)

/-- The off-diagonal product is nonzero and both entries are equal. -/
def CyclicCase (μ : ℂ) : Prop :=
  ∃ p : Fin 7 → ℂ, p 6 ≠ 0 ∧ IsingIdentity μ (CyclicDescent.model p)

/-- Existence for the entire gauge closure reduces to three remaining problems. -/
theorem common_iff (μ : ℂ) :
    (∃ T : Blocks ℂ, (∃ P : Ray → (Mat ℂ)ˣ, Cube.CommonAction (Walk.gauge P T)) ∧
      IsingIdentity μ T) ↔ Uniform μ ∨ SpinCase μ ∨ CyclicCase μ := by
  have he : (∃ T : Blocks ℂ, (∃ P : Ray → (Mat ℂ)ˣ, Cube.CommonAction (Walk.gauge P T)) ∧
      IsingIdentity μ T) ↔ (∃ T, Cube.CommonAction T ∧ IsingIdentity μ T) := by
    constructor
    · rintro ⟨T, ⟨P,hP⟩, hT⟩
      exact ⟨_, hP, (Cube.gauge_identity_iff μ P T).mpr hT⟩
    · rintro ⟨T,hT,hm⟩
      refine ⟨T,⟨1, ?_⟩,hm⟩
      have e : Walk.gauge 1 T = T := by funext u v; simp [Walk.gauge]
      rwa [e]
  rw [he, Cube.classify_ising_nontriangular]
  constructor
  · rintro (⟨a,c,b,x,y,w,h⟩ | h | ⟨A,C,M,ha,hc,hn,h⟩)
    · obtain ⟨_,d,_,hm⟩ := Spin.identity_reduction h
      refine .inr (.inl ⟨a,(b-w)/2,(x+y)/2,d,?_,hm⟩)
      intro hz
      rw [hz] at hm
      exact Spin.no_identity_of_n_zero _ _ _ _ hm
    · exact .inl h
    · exact .inr (.inr (CyclicDescent.symmetric A C M ha hc hn h))
  · rintro (h | ⟨a,m,n,d,_,h⟩ | ⟨p,hp,h⟩)
    · exact .inr (.inl h)
    · refine .inl ⟨a,0,m+d,n,n,d-m,?_⟩
      rw [zero_smul, Spin.rule_eq_block]
      exact h
    · refine .inr (.inr ⟨!![p 0,0;0,p 1], !![p 2,0;0,p 3], !![p 4,p 6;p 6,p 5],
        ?_,?_,mul_ne_zero hp hp,?_⟩)
      · intro i j hne; fin_cases i <;> fin_cases j <;> first | rfl | exact (hne rfl).elim
      · intro i j hne; fin_cases i <;> fin_cases j <;> first | rfl | exact (hne rfl).elim
      · rw [Permutation.opposite_entries]
        exact h

end Turns
