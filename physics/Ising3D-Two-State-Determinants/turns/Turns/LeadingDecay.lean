import Turns.DecayDerivative
import Turns.LeadingTrace

/-!
# The one-active-label implication from decay

Combine the Laurent projection and derivative arguments with the three
leading equations from §5 of `research/directional_turns/cyclic.md`.
The Taylor derivative is integral at each grouped parameter monomial.
A common scalar may clear losses when summing by parameter degree.
-/

namespace Turns.Leading

open scoped PowerSeries LaurentPolynomial

variable {R F : Type*} [CommRing R] [NormedField F] [IsUltrametricDist F]

/-- At the three selected poles, the factors from the derivative all
have norm one. -/
theorem selected_norm {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 8) (h₃ : ‖(3 : F)‖ < 1) :
    ‖(k : F)‖ = 1 := by
  rcases hk with rfl | rfl | rfl
  · rw [Nat.cast_one, norm_one]
  · rw [Nat.cast_ofNat, norm_two h₃]
  · rw [Nat.cast_ofNat, show (8 : F) = 2 ^ 3 by ring, norm_pow, norm_two h₃, one_pow]

/-- A remainder described by the Laurent polynomials attached to grouped
monomials, before estimating the norm of their projected coefficients. -/
def TaylorRemainder (φ : R →+* F) (x : Parameters F) (k : ℕ)
    (removed : ℕ → ℕ → Prop) (r : F) : Prop :=
  ∃ (ι : Type) (f : ι → F), HasSum f r ∧ ∀ s, ∃ (w : TraceIndex) (g : F[T;T⁻¹]),
    f s = g.coeff (-(k : ℤ)) * w.traceProduct x ∧
    (∀ n, PowerSeries.coeff n (PowerSeries.X * d⁄dX (Decay.expand g)) ∈ φ.range) ∧
    k ≤ poleBound (activeWord w.active w.axis) ∧
    (removed (w.countα + w.countξ) w.countγ → w.extra)

theorem TaylorRemainder.integral {φ : R →+* F} {x : Parameters F} {k : ℕ}
    {removed : ℕ → ℕ → Prop} {r : F} (h : TaylorRemainder φ x k removed r)
    (hφ : ∀ a, ‖φ a‖ ≤ 1) (h₃ : ‖(3 : F)‖ < 1) (hk : k = 1 ∨ k = 2 ∨ k = 8) :
    TraceRemainder x k removed r := by
  obtain ⟨ι, f, hf, ht⟩ := h
  refine ⟨ι, f, hf, fun s => ?_⟩
  obtain ⟨w, g, he, hd, hp, hr⟩ := ht s
  refine ⟨w, g.coeff (-(k : ℤ)), he, ?_, hp, hr⟩
  obtain ⟨a, ha⟩ := Decay.weighted_principal_mem hd k
  have hnorm := hφ a
  rwa [ha, norm_mul, selected_norm hk h₃, one_mul] at hnorm

/-- At the low poles remove all minimum-weight terms without slow
factors. At the eighth pole remove just the pure alternating term. -/
def TaylorPrincipalParts (φ : R →+* F) (x : Parameters F) (P : ℕ → F) : Prop :=
  ∀ k : ℕ, k = 1 ∨ k = 2 ∨ k = 8 →
    TaylorRemainder φ x k
      (if k = 8 then fun n l => n = 0 ∧ l = 10 else fun n l => n + l = k + 1)
      (P k - if k = 8 then twoAxisForm x.γ else singleAxisForm k x.α x.κ)

theorem TaylorPrincipalParts.integral {φ : R →+* F} {x : Parameters F} {P : ℕ → F}
    (h : TaylorPrincipalParts φ x P) (hφ : ∀ a, ‖φ a‖ ≤ 1) (h₃ : ‖(3 : F)‖ < 1) :
    PrincipalParts x P :=
  ⟨(h 1 (by decide)).integral hφ h₃ (by decide),
   (h 2 (by decide)).integral hφ h₃ (by decide),
   (h 8 (by decide)).integral hφ h₃ (by decide)⟩

omit [IsUltrametricDist F] in
/-- If the scaled principal coefficient is the projection of an adically
convergent sum with decaying Taylor expansion, the coefficient is zero. -/
theorem projected_zero {I : Ideal R} [IsHausdorff I R] {φ : R →+* F}
    {b p : F} {G : ℕ → R[T;T⁻¹]} {L : R⟦X⟧} {k : ℕ}
    (hb : b ≠ 0) (hG : Decay.Uniform I G)
    (hL : ∀ n, Decay.HasAdicSum I (fun i => PowerSeries.coeff n (Decay.expand (G i)))
      (PowerSeries.coeff n L))
    (hd : Decay.Decays I L) (hk : 0 < k)
    (hp : ∃ a : R, Decay.HasAdicSum I (fun i => (G i).coeff (-(k : ℤ))) a ∧
      φ a = b * p) : p = 0 := by
  obtain ⟨a, ha, he⟩ := hp
  have hz := Decay.principal_eq_zero hG hL hd (by omega : -(k : ℤ) < 0) ha
  rw [hz, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hb

open CyclicAlgebra in
/-- The scalar endpoint follows from adic Taylor decay, a common cutoff
for the scaled Laurent expansion, and the three trace expansions with
coefficientwise integral Taylor derivative. -/
theorem scalar_endpoint_of_decay {I : Ideal R} [IsHausdorff I R] {φ : R →+* F}
    {x : Parameters F} {P : ℕ → F} {U : Full F} {c₁ x₁ u v c₂ x₂ : F}
    {b : F} {G : ℕ → R[T;T⁻¹]} {L : R⟦X⟧}
    (hu : IsUnit (1 - U * M c₁ x₁ u v c₂ x₂).det)
    (ht : transform U (M c₁ x₁ u v c₂ x₂) = x.block)
    (hrev : c₁ ^ 2 + c₂ ^ 2 = 0) (hx : x.Small)
    (h₃ : ‖(3 : F)‖ < 1) (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (h : TaylorPrincipalParts φ x P)
    (hb : b ≠ 0) (hG : Decay.Uniform I G)
    (hL : ∀ n, Decay.HasAdicSum I (fun i => PowerSeries.coeff n (Decay.expand (G i)))
      (PowerSeries.coeff n L))
    (hd : Decay.Decays I L)
    (hp : ∀ k : ℕ, 0 < k → ∃ a : R,
      Decay.HasAdicSum I (fun i => (G i).coeff (-(k : ℤ))) a ∧ φ a = b * P k) :
    c₁ = 0 ∧ x₁ = 0 ∧ u * v = 0 ∧ c₂ = 0 := by
  have hz (k : ℕ) (hk : 0 < k) : P k = 0 :=
    projected_zero hb hG hL hd hk (hp k hk)
  exact (h.integral hφ h₃).scalar_endpoint hu ht hrev h₃ hx
    (hz 1 (by decide)) (hz 2 (by decide)) (hz 8 (by decide))

end Turns.Leading
