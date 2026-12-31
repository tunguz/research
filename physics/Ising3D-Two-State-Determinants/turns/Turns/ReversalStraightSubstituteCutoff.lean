import Turns.ReversalStraightSubstituteZero

/-!
# Choosing finite truncations for all four straight coefficient tests

At each parameter monomial one first chooses the logarithm truncation
and then the active inverse truncation. A common pair exists over any
finite collection of monomials. No uniformity in the unbounded degrees
is required.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Filter Mark
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K]
    {x : Point K} {P : Exp → ℕ → K} {y : K} {c : ℚ}

def MomentEq (a : Input x P c y) (d : Exp) (n t : ℕ) : Prop :=
  ∀ j : ℕ, (j:K) * moment (Mark.Projection.row K n t) d j = nextCoeff a j d

def Stable (a : Input x P c y) : Prop :=
  ∀ d, ∀ᶠ n in atTop, ∀ᶠ t in atTop, MomentEq a d n t

def tests := Finset.Iic (fun _ : Fin 6 => 12)

theorem test_mem {d : Exp} {n : ℕ} (hd : weight d = n) (h0 : d 5 = 0)
    (hn : n ≤ 12) : d ∈ tests := by
  have h (i : Fin 6) : wt i * d i ≤ n := by
    rw [←hd]
    exact Finset.single_le_sum (f := fun j => wt j*d j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [tests,Finset.mem_Iic]
  intro i
  specialize h i
  fin_cases i <;> simp [wt] at h ⊢ <;> omega

structure Cutoff (a : Input x P c y) where
  N : ℕ
  T : ℕ
  n : Exp → ℕ
  t : Exp → ℕ
  valid : ∀ d, MomentEq a d (n d) (t d)
  common : ∀ d ∈ tests, n d = N ∧ t d = T

variable {a : Input x P c y}

theorem Stable.choose (h : Stable a) (f : ℕ → ℕ) :
    ∃ u : Cutoff a, 12 < u.N ∧ f u.N < u.T := by
  have ha : ∀ᶠ n in (atTop : Filter ℕ), ∀ d ∈ tests, ∀ᶠ t in atTop, MomentEq a d n t :=
    (eventually_all_finset tests).mpr fun d _ => h d
  obtain ⟨N,hN,hv⟩ := ((eventually_gt_atTop 12).and ha).exists
  have hb : ∀ᶠ t in (atTop : Filter ℕ), ∀ d ∈ tests, MomentEq a d N t :=
    (eventually_all_finset tests).mpr hv
  obtain ⟨T,hT,hv'⟩ := ((eventually_gt_atTop (f N)).and hb).exists
  have hz : ∀ d, ∃ n t, MomentEq a d n t ∧ (d ∈ tests → n=N ∧ t=T) := by
    intro d
    by_cases hd : d ∈ tests
    · exact ⟨N,T,hv' d hd,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨n,hn⟩ := (h d).exists
    obtain ⟨t,ht⟩ := hn.exists
    exact ⟨n,t,ht,fun he => (hd he).elim⟩
  choose n t hnt using hz
  exact ⟨⟨N,T,n,t,fun d => (hnt d).1,fun d => (hnt d).2⟩,hN,hT⟩

def Cutoff.logs (u : Cutoff a) : LogRows a :=
  LogRows.of_moments a (fun d => Mark.Projection.row K (u.n d) (u.t d))
    (fun d => Mark.Projection.row_good K (u.n d) (u.t d)) u.valid

theorem Cutoff.bare (u : Cutoff a) (d : Exp) : (u.logs d).BareBound :=
  fun m hm => (Mark.Projection.row_bare K (u.n d) (u.t d) m hm).clear

theorem Cutoff.coeff (u : Cutoff a) (d : Exp) (hd : d ∈ tests) :
    (u.logs d).F = Mark.clear (Mark.Projection.row K u.N u.T) := by
  change Mark.clear (Mark.Projection.row K (u.n d) (u.t d)) = _
  rw [(u.common d hd).1,(u.common d hd).2]

end Turns.Reversal.Straight.Infinity
