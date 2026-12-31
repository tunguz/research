import Turns.ReversalMixedFactors
import Turns.ReversalMixedInitial

/-!
# Exact branch forcing from matching principal coefficients

The hypotheses are evaluations of the projected coefficients. They do
not require an implicit-function uniqueness theorem, a formal factorization
by roots, or an a priori choice of a lower bound on their separation.
-/
namespace Turns.ReversalMixed

variable {R k : Type*} [CommRing R] [Field k]

/-- Keep the multiplier ρ on both sides. This avoids loss of precision
when proving the branch roots at the second scale. -/
def ScaledZero (I : Ideal R) (ρ : R) (f : PowerSeries R) (a : R) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ d ≥ N, ρ * (PowerSeries.trunc d f).eval a ∈ I^n

def divideIdeal (ρ : R) (J : Ideal R) : Ideal R where
  carrier := {x | ρ*x ∈ J}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ρ * (a+b) ∈ J
    rw [mul_add]; exact J.add_mem ha hb
  smul_mem' t a ha := by
    change ρ * (t*a) ∈ J
    rw [mul_left_comm]; exact J.mul_mem_left t ha

theorem scaled_roots [IsDomain R] {I : Ideal R} [IsHausdorff I R]
    (φ : R →+* k) (hu : ∀ x, φ x ≠ 0 → IsUnit x)
    (a b x : R) (ha : φ a = 0) (hb : φ b = 0) (hx : φ x = 0) (hd : b ≠ a)
    (ρ : R) (hρ : ρ ≠ 0) (f : PowerSeries R) (hf : φ (PowerSeries.coeff 2 f) ≠ 0)
    (pa : ScaledZero I ρ f a) (pb : ScaledZero I ρ f b) (px : ScaledZero I ρ f x) :
    x = a ∨ x = b := by
  have h : ρ * ((b-a)*(x-a)*(x-b)) = 0 := by
    apply separated (I := I)
    intro n
    obtain ⟨n₁,h₁⟩ := pa n
    obtain ⟨n₂,h₂⟩ := pb n
    obtain ⟨n₃,h₃⟩ := px n
    let d := n₁+n₂+n₃+3
    change _ ∈ divideIdeal ρ (I^n)
    apply vdM φ hu _ a b x ha hb hx (PowerSeries.trunc d f) _
      (h₁ d (by unfold d; omega)) (h₂ d (by unfold d; omega)) (h₃ d (by unfold d; omega))
    rwa [PowerSeries.coeff_trunc, ite_eq_left (by unfold d; omega : 2 < d)]
  simpa [mul_eq_zero, sub_eq_zero, hd, hρ] using h

/-- P and Q divide p and q by E. All relations are written without divisions. -/
structure Candidate (j : Bool) (u ρ P Q B : R) : Prop where
  p : u*P = 2*(1-u*ρ)
  q : u*Q = (if j then 1 else -2)+u*ρ
  b : 2*B = (if j then 3*u-1 else 2-3*u)

theorem Candidate.realize [IsDomain R] [CharZero R] {j : Bool} {u ρ E P Q B : R}
    (h : Candidate j u ρ P Q B) (he : 2*E = u*(u-1)) :
    Branch j u ρ (E*P) (E*Q) B := by
  refine ⟨?_,?_,h.b⟩
  · apply mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0)
    linear_combination P*he + (u-1)*h.p
  · linear_combination Q*he + (u-1)*h.q

variable [CharP k 3]

theorem candidate_exists (φ : R →+* k) (hu : ∀ x, φ x ≠ 0 → IsUnit x)
    (j : Bool) {u : R} (h : φ u = 1) (ρ : R) :
    ∃ P Q B, Candidate j u ρ P Q B := by
  obtain ⟨v,hv⟩ := (hu u (by rw [h]; exact one_ne_zero)).exists_right_inv
  obtain ⟨w,hw⟩ := (hu 2 (by rw [map_ofNat]; exact unit_two)).exists_right_inv
  refine ⟨v*(2*(1-u*ρ)), v*((if j then 1 else -2)+u*ρ),
    w*(if j then 3*u-1 else 2-3*u), ?_,?_,?_⟩ <;>
    rw [← mul_assoc] <;> simp [hv,hw]

theorem Candidate.residues (φ : R →+* k) {j : Bool} {u ρ P Q B : R}
    (h : Candidate j u ρ P Q B) (hu : φ u = 1) (hr : φ ρ = 0) :
    φ P = 2 ∧ φ Q = 1 ∧ φ B = 1 := by
  have h₁ := congrArg φ h.p
  have h₂ := congrArg φ h.q
  have h₃ := congrArg φ h.b
  have hn : -(2 : k) = 1 := by linear_combination -char_three (k := k)
  have hc : -(1 : k) = 2 := by linear_combination -char_three (k := k)
  refine ⟨?_,?_,?_⟩
  · simpa [map_ofNat,hu,hr] using h₁
  · cases j <;> simpa [map_ofNat,hu,hr,hn] using h₂
  · apply mul_left_cancel₀ (unit_two (k := k))
    cases j <;> simpa [map_ofNat,hu,char_three (k := k),hc] using h₃

omit [CharP k 3] in
theorem separated_candidates [IsDomain R] [CharZero R]
    (φ : R →+* k) {u ρ P₀ Q₀ B₀ P₁ Q₁ B₁ : R} (hu : φ u = 1)
    (h₀ : Candidate false u ρ P₀ Q₀ B₀) (h₁ : Candidate true u ρ P₁ Q₁ B₁) :
    B₁ - 1 ≠ B₀ - 1 := by
  have hb : 2*(B₁-B₀) = 3*(2*u-1) := by
    have e₀ : 2*B₀ = 2-3*u := h₀.b
    have e₁ : 2*B₁ = 3*u-1 := h₁.b
    linear_combination e₁-e₀
  intro e
  rw [sub_left_inj.mp e, sub_self, mul_zero] at hb
  have h := (mul_eq_zero.mp hb.symm).resolve_left (by norm_num)
  have h' := congrArg φ h
  rw [map_sub, map_mul, map_ofNat, hu, map_one, map_zero, mul_one] at h'
  exact one_ne_zero (α := k) (by linear_combination h')

/-- The input left to the projected-coefficient calculation.

* f is the eliminated L₂/ρ with coordinate B-1.
* The multiplied evaluations ρ f vanish at the match and each candidate.
* L₁ and D₁ can be approximated jointly at each precision, with
  invertible Jacobian in the coordinates P-2 and Q-1.

The statement does not assume P or Q agrees with either candidate.
-/
structure PrincipalData (φ : R →+* k) (I : Ideal R) (u ρ P Q B : R)
    (f : PowerSeries R) : Prop where
  initial : LeadingEquation (PowerSeries.map φ f)
  match_zero : ScaledZero I ρ f (B-1)
  branch_zero : ∀ (j : Bool) (p q b : R), Candidate j u ρ p q b →
    ScaledZero I ρ f (b-1)
  shared : ∀ (j : Bool) (p q : R), Candidate j u ρ p q B →
    SameSystem φ I (P-2) (Q-1) (p-2) (q-1)

theorem force_branch [IsDomain R] [CharZero R] {I : Ideal R} [IsHausdorff I R]
    (φ : R →+* k) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    {u E ρ P Q B : R} (hu : φ u = 1) (he : 2*E = u*(u-1))
    (hr : φ ρ = 0) (hn : ρ ≠ 0)
    (hP : φ P = 2) (hQ : φ Q = 1) (hB : φ B = 1)
    {f : PowerSeries R} (h : PrincipalData φ I u ρ P Q B f) :
    ∃ j : Bool, Branch j u ρ (E*P) (E*Q) B := by
  obtain ⟨p,q,b,h₀⟩ := candidate_exists φ units false hu ρ
  obtain ⟨p',q',b',h₁⟩ := candidate_exists φ units true hu ρ
  have hf := (quadratic_order h.initial).2.2
  rw [PowerSeries.coeff_map] at hf
  have hbb := scaled_roots φ units (b-1) (b'-1) (B-1)
    (by rw [map_sub, map_one, (h₀.residues φ hu hr).2.2, sub_self])
    (by rw [map_sub, map_one, (h₁.residues φ hu hr).2.2, sub_self])
    (by rw [map_sub, map_one, hB, sub_self]) (separated_candidates φ hu h₀ h₁)
    ρ hn f hf (h.branch_zero _ _ _ _ h₀) (h.branch_zero _ _ _ _ h₁) h.match_zero
  obtain ⟨j, p'',q'',hc⟩ : ∃ (j : Bool) (a b : R), Candidate j u ρ a b B := by
    rcases hbb with h | h
    · rw [sub_left_inj.mp h]
      exact ⟨false,p,q,h₀⟩
    · rw [sub_left_inj.mp h]
      exact ⟨true,p',q',h₁⟩
  obtain ⟨ha,hb,_⟩ := hc.residues φ hu hr
  obtain ⟨ep,eq⟩ := jacobian_unique φ units
    (by rw [map_sub, map_ofNat, hP, sub_self])
    (by rw [map_sub, map_one, hQ, sub_self])
    (by rw [map_sub, map_ofNat, ha, sub_self])
    (by rw [map_sub, map_one, hb, sub_self]) (h.shared j p'' q'' hc)
  rw [sub_left_inj.mp ep, sub_left_inj.mp eq]
  exact ⟨j,hc.realize he⟩

end Turns.ReversalMixed
