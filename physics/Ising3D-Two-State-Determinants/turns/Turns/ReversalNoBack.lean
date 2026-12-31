import Turns.ReversalVerified
import Turns.ReversalNoBackPole
import Turns.ReversalNoBackScalar

/-!
# Unconditional exclusion of uniform nonbacktracking two-state walks

Each straight step uses A, each perpendicular step B, and an immediate
reversal has zero weight. No assumptions are made on commutativity,
nondegeneracy or the multiplier. The proof uses the primary prime-three
checks and the first-pole expansion, without any secondary chart tables.
-/

noncomputable section
namespace Turns.Reversal
open Walk Poles

theorem Poles.Normalized.no_back {Q : ℚ} {s : ℂ_[3]} {A B : Mat ℂ_[3]}
    {p : Pt (integers ℂ_[3])} (h : Normalized Q s A B 0 p) (hq : Q ≠ 0) : False := by
  have hr : residue (p 2) = 0 := by
    rw [valnorm_lt, h.repr.val]
    simp [compressed]
  obtain ⟨hs, hp⟩ := h.at_zero_reversal hq hr
  obtain ⟨ha,hb,_,hd,he,hg,_,_⟩ := h.first_bounds hp
  obtain ⟨t,δ,y,ht,hrow⟩ := ReversalFirst.noBack_to_diagonal CycleScale.norm_three
    h.nonzero hs h.eq ha hb hd he hg
  exact no_scalar_rows hq ht hrow

private theorem ternary_no_back {q : ℚ} {A B : Mat ℂ_[3]}
    (h : Matches Pressure.coeff (algebraMap ℚ ℂ_[3] q) (ruleOf A B 0)) : False := by
  have hq : q ≠ 0 := fun e => Precision.match_ne_zero h (by rw [e,map_zero])
  obtain ⟨s,hs,hp,hs'⟩ := exists_scale (compressed A B 0)
  let p : Pt (integers ℂ_[3]) := fun j => ⟨s ^ weight j * compressed A B 0 j, hp j⟩
  have hnorm : Normalized (-2/q) s (s • A) (s • B) (s • (0 : Mat ℂ_[3])) p :=
    ⟨hs,hs',funext fun j => (compressed_scale s A B 0 j).symm,scaled_solution hq h s⟩
  rw [smul_zero] at hnorm
  exact hnorm.no_back (div_ne_zero (by norm_num) hq)

/-- All coefficient equations are retained in a single specialization.
Only the specialized multiplier needs to be rational. -/
theorem no_back_match {K : Type*} [Field K] [CharZero K]
    (μ : K) (A B : Mat K) : ¬ Matches Pressure.coeff μ (rule A 0 (fun _ _ => B)) := by
  intro h
  obtain ⟨L, _, φ, hr, hφ⟩ := h.specialize
  have h0 : φ 0 = 0 := by simpa using hr 0
  rw [map_rule,Matrix.map_zero φ h0] at hφ
  obtain ⟨q,hq⟩ := Rational.multiplier_numberField hφ
  let ψ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[3]).comp L.val
  have hψ := hφ.map ψ
  rw [← hq, ψ.commutes, map_rule, Matrix.map_zero ψ (map_zero ψ)] at hψ
  exact ternary_no_back (A := (A.map φ).map ψ) (B := (B.map φ).map ψ) hψ

/-- The six-parameter uniform nonbacktracking family is excluded over ℂ. -/
theorem no_backtracking (μ : ℂ) (A B : Mat ℂ) :
    ¬ IsingIdentity μ (rule A 0 (fun _ _ => B)) := by
  rw [identity_iff]
  exact no_back_match μ A B

/-- One common finite cutoff suffices for the whole family. -/
theorem no_backtracking_finite :
    ∃ N : ℕ, ∀ (μ : ℂ) (A B : Mat ℂ), ¬ Through N μ (rule A 0 (fun _ _ => B)) := by
  obtain ⟨N, _, hN⟩ := Rational.finite_jet
  exact ⟨N, fun μ A B h => no_backtracking μ A B (hN μ _ h).1⟩

end Turns.Reversal
