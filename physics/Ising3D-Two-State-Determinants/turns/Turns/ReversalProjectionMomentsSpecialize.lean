import Turns.ReversalProjectionMomentsBridge

/-!
# All orders of the projected quotient after substituting a₀ = ρ/Y

Take the coefficient ring to have two extra variables, ρ and a₀. This
provides an independent, second proof of local finiteness, directly in
the coordinates of the projected tensor. The index n is total degree
in p,E,q and the remaining parameters may stay in the base ring.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments
open PowerSeries Finset

namespace Scale
variable {R : Type*} [CommRing R]

abbrev Base (R : Type*) [CommRing R] := R⟦X⟧⟦X⟧

def data (M B p E q ℓ : R) : Input (Base R) :=
  ⟨X, C (C M), C (C B), C X, C (C ℓ), C (C p), C (C q), C (C E)⟩

theorem exponent_iff (b l t r : ℕ) (a : ℤ) :
    ((b : ℤ) - l = a ∧ t+l = r) ↔
      (l ≤ r ∧ 0 ≤ a+l ∧ b = (a+l).toNat ∧ t = r-l) := by omega

variable (D : Input (Base R)) [Algebra ℚ R]

/-- Coefficient from the l-th power of a₀. -/
def part (G : Phases (Base R) → Base R) (a : ℤ) (r n l : ℕ) : R :=
  if l ≤ r ∧ 0 ≤ a + l then
    coeff (r-l) (coeff l (G (coeff n (coeff (a+l).toNat (logOf D.quotient)))))
  else 0

def evaluate (G : Phases (Base R) → Base R) (a : ℤ) (r n : ℕ) : R :=
  ∑ l ∈ range (r+1), part D G a r n l

theorem hasSum [TopologicalSpace R] (G : Phases (Base R) → Base R)
    (a : ℤ) (r n : ℕ) :
    HasSum (part D G a r n) (evaluate D G a r n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro l hl
  rw [part, ite_eq_right (by simp only [mem_range] at hl; omega)]

theorem lower (G : Phases (Base R) → Base R) (a : ℤ) (r n : ℕ)
    (ha : a < -(r : ℤ)) : evaluate D G a r n = 0 := by
  exact sum_eq_zero fun l _ => ite_eq_right (by omega)

def J (m : ℕ) :=
  evaluate D fun F => active (omegaSeries R⟦X⟧) (xi R⟦X⟧) F m

def full :=
  let s := fun j => omegaSeries R⟦X⟧ j + 2 * xi R⟦X⟧ j
  evaluate D fun F => project F s s s

theorem formula (a : ℤ) (r n : ℕ) :
    full D a r n = J D 0 a r n + 6 * J D 1 a r n + 12 * J D 2 a r n + 8 * J D 3 a r n := by
  unfold full J evaluate
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold part
  split
  · have he := tensor (D.cyclic_log (a+l).toNat n) (omegaSeries R⟦X⟧) (xi R⟦X⟧)
    simpa [active, coeff_ofNat_mul] using congrArg (fun f => coeff (r-l) (coeff l f)) he
  · ring

theorem active_order (m : ℕ) (a : ℤ) (r n : ℕ) (hn : n < m) (hm : m ≤ 3) :
    J D m a r n = 0 := by
  unfold J evaluate
  apply sum_eq_zero
  intro l _
  rw [part]
  split
  · have h := active_vanish (omegaSeries R⟦X⟧) (xi R⟦X⟧)
      (fun j hj => by simp [xi_eq, not_lt_of_ge hj]) (D.log_bound (a+l).toNat n) hn hm
    rw [h, map_zero, map_zero]
  · rfl

def cc (R : Type*) [CommRing R] : Base R →+* R := constantCoeff.comp constantCoeff

def collapse (R : Type*) [CommRing R] : Phases (Base R) →+* R :=
  AddMonoidAlgebra.liftNCRingHom (cc R) 1 fun _ _ => Commute.all _ _

omit [Algebra ℚ R] in
theorem collapse_single (e : Exponents) (a : Base R) :
    collapse R (AddMonoidAlgebra.single e a) = cc R a := by
  simp [collapse]

omit [Algebra ℚ R] in
theorem cc_omega (j : ℤ) : cc R (omegaSeries R⟦X⟧ j) = 1 := by
  rw [cc, RingHom.comp_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, omega_coeff]
  simp

omit [Algebra ℚ R] in
theorem inactive (P : Phases (Base R)) :
    cc R (active (omegaSeries R⟦X⟧) (xi R⟦X⟧) P 0) = collapse R P := by
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  simp only [map_finsuppSum, collapse_single]
  simp [active, project, map_finsuppSum, cc_omega]

def reduce (R : Type*) [CommRing R] : First (Base R) →+* R := (collapse R).comp constantCoeff

omit [Algebra ℚ R] in
theorem reduce_quotient (ha : cc R D.a₀ = 0) (hr : cc R D.ρ = 0) (hl : cc R D.ℓ = 0) :
    PowerSeries.map (reduce R) D.quotient = 1 := by
  simp [Input.quotient, Input.delta, Input.H, Input.L, Input.F, Input.firstTerm, Input.zeroTerm,
    Input.w, reduce, const, V, collapse_single, ha, hr, hl]

theorem reduce_log (ha : cc R D.a₀ = 0) (hr : cc R D.ρ = 0) (hl : cc R D.ℓ = 0) :
    PowerSeries.map (reduce R) (logOf D.quotient) = 0 := by
  have hs : HasSubst (D.quotient - 1) :=
    .of_constantCoeff_zero' (by simp [D.quotient_constant])
  rw [logOf_eq]
  change MvPowerSeries.map (reduce R) _ = _
  rw [map_subst hs, map_log]
  change subst (PowerSeries.map (reduce R) (D.quotient - 1)) _ = _
  rw [map_sub, map_one, reduce_quotient D ha hr hl, sub_self]
  exact subst_zero_of_constantCoeff_zero constantCoeff_log

theorem inactive_zero (ha : cc R D.a₀ = 0) (hr : cc R D.ρ = 0) (hl : cc R D.ℓ = 0) (a : ℤ) :
    J D 0 a 0 0 = 0 := by
  rw [J, evaluate, sum_range_one, part]
  split
  · have h := congrArg (coeff (a + (0:ℕ)).toNat) (reduce_log D ha hr hl)
    rw [coeff_map, map_zero] at h
    simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff_apply]
    exact (inactive _).trans h
  · rfl

theorem no_constant (M B p E q : R) (m : ℕ) (hm : m ≤ 3) (a : ℤ) :
    J (data M B p E q 0) m a 0 0 = 0 := by
  by_cases h : m = 0
  · subst m
    apply inactive_zero <;> simp [data, cc]
  exact active_order _ _ _ _ _ (by omega) hm

end Scale
end Turns.Reversal.ProjectionMoments
