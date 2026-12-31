import Turns.Remaining
import Turns.CycleResidueExclusion

/-! # The common-action problem reduces exactly to the uniform reversal problem

An individual matching walk in the gauge closure has a uniform or a
triangular cyclic representative. In the latter case one can discard the
off-diagonal entries of the turns without changing any moment. This last
operation need not be an invertible change of basis.
-/

noncomputable section
namespace Turns
open Walk
open Permutation (D)

def RemainingRule (T : Blocks ℂ) : Prop :=
  (∃ A C M, T = rule A C (fun _ _ => M)) ∨
  ∃ A C M : Mat ℂ, A.IsDiag ∧ C.IsDiag ∧ M 0 1 * M 1 0 = 0 ∧
    T = rule A C (cyclicTurns M (D * M * D))

theorem remaining_of_match {μ : ℂ} {T : Blocks ℂ} (h : IsingIdentity μ T)
    (hc : ∃ P : Ray → (Mat ℂ)ˣ, Cube.CommonAction (gauge P T)) :
    ∃ Q : Ray → (Mat ℂ)ˣ, RemainingRule (gauge Q T) := by
  obtain ⟨Q,hn⟩ := (Cube.gauge_iff T).mp hc
  have hi := (Cube.gauge_identity_iff μ Q T).mpr h
  refine ⟨Q, ?_⟩
  rcases hn with ⟨a,c,b,x,y,w,he⟩ | hu | ⟨A,C,M,ha,hc,he⟩
  · rw [he] at hi
    exact (SpinCertSharp.no_rule a c b x y w μ ((through_iff _ _ _).mpr
      (fun k _ => congrArg (PowerSeries.coeff k) hi))).elim
  · exact .inl hu
  · rw [he] at hi
    exact .inr ⟨A,C,M,ha,hc,by_contra fun hz => CycleResidue.no_cyclic ha hc hz μ hi,he⟩

theorem moments_uniform_of_match {μ : ℂ} {T : Blocks ℂ} (h : IsingIdentity μ T)
    (hc : ∃ P : Ray → (Mat ℂ)ˣ, Cube.CommonAction (gauge P T)) :
    ∃ A C B, ∀ n, moment T n = moment (rule A C (fun _ _ => B)) n := by
  obtain ⟨Q,hh⟩ := remaining_of_match h hc
  rcases hh with ⟨A,C,B,hB⟩ | ⟨A,C,M,hA,hC,hz,he⟩
  · exact ⟨A,C,B, fun n => by rw [← moment_gauge Q T, hB]⟩
  · exact ⟨A,C,Matrix.diagonal M.diag,fun n => by
      rw [← moment_gauge Q T, he, Cube.triangular_moment hA hC hz]⟩

theorem common_uniform_iff (μ : ℂ) :
    (∃ T : Blocks ℂ, (∃ P : Ray → (Mat ℂ)ˣ, Cube.CommonAction (gauge P T)) ∧
      IsingIdentity μ T) ↔ Uniform μ := by
  rw [common_two_iff, or_iff_left (CycleResidue.no_complex μ)]

theorem common_finite_uniform_iff :
    CommonFinite ↔ ∀ q : ℚ, q ≠ 0 → ¬ UniformOver q := by
  rw [common_finite_two_iff]
  exact ⟨fun h q hq => (h q hq).1, fun h q hq => ⟨h q hq, CycleResidue.exclusion hq⟩⟩

theorem common_finite_no_uniform :
    CommonFinite ↔ ∀ (μ : ℂ) (A B C : Mat ℂ),
      ¬ IsingIdentity μ (rule A C (fun _ _ => B)) := by
  rw [common_finite_uniform_iff]
  constructor
  · intro hn μ A B C h
    obtain ⟨q, rfl⟩ := Rational.identity_multiplier h
    exact hn q (fun hq => h.nonzero (by rw [hq, map_zero]))
      ((uniform_over_iff q).mpr ⟨A,C,B,h⟩)
  · intro hn q _ hu
    obtain ⟨A,C,B,h⟩ := (uniform_over_iff q).mp hu
    exact hn _ A B C h

end Turns
