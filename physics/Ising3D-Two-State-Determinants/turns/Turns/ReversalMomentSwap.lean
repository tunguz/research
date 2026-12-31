import Turns.ReversalMomentSwapFubini
import Turns.ReversalMomentAnalytic
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Evaluation of the inactive-axis projections in the uniform moment bound

A marker degree is fixed in the inner finite expansion. Each coefficient
projection and the unrestricted marker sum are bounded by the same estimates.
The two sums can therefore be interchanged before the three-index test.
-/

noncomputable section
namespace Turns.ReversalMoment.Analytic

open PowerSeries

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {a : Root (D K)} {μ η ρ : ℝ}

/-- The coefficient of τ^(2j−1−k) in the jth power of the root.
The shift h ranges over all possible j, including the first one. -/
def term (a : Root (D K)) (k h : ℕ) : D K :=
  let j := k/2+1+h
  (a.polynomial^j).coeff (2*j-(k+1))

/-- Constant phase term at marker degree m. -/
def entry (Y : D K) (m : ℕ) : K :=
  (coeff m (Y : (Inact K)⟦X⟧)).coeff 0

def entryHom (K : Type) [NormedField K] [IsUltrametricDist K] (m : ℕ) : D K →+ K where
  toFun Y := entry Y m
  map_zero' := by simp [entry]
  map_add' Y Z := by
    change (coeff m ((Y : (Inact K)⟦X⟧) + (Z : (Inact K)⟦X⟧))).coeff 0 = _
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    rfl

theorem term_bound (h₀ : Bounded (a.a₀ : (Inact K)⟦X⟧) (ρ^2*η))
    (h₁ : Bounded (a.a₁ : (Inact K)⟦X⟧) (ρ*μ))
    (h₂ : Bounded (a.a₂ : (Inact K)⟦X⟧) μ) (u v w : ℕ) :
    Bounded ((↑(a.a₀^u * a.a₁^v * a.a₂^w : D K)) : (Inact K)⟦X⟧)
      (ρ^(2*u+v) * (μ^(v+w) * η^u)) := by
  have h := ((h₀.pow u).mul (h₁.pow v)).mul (h₂.pow w)
  rw [show (ρ^2*η)^u * (ρ*μ)^v * μ^w = ρ^(2*u+v) * (μ^(v+w) * η^u)
      by rw [pow_add,pow_mul,pow_add]; ring] at h
  exact h

theorem entry_bound (h₀ : Bounded (a.a₀ : (Inact K)⟦X⟧) η)
    (h₁ : Bounded (a.a₁ : (Inact K)⟦X⟧) μ)
    (h₂ : Bounded (a.a₂ : (Inact K)⟦X⟧) μ) (m : ℕ) :
    Bound a (entryHom K m) 1 μ η := by
  have h₀' : Bounded (a.a₀ : (Inact K)⟦X⟧) ((1:ℝ)^2*η) := by simpa using h₀
  have h₁' : Bounded (a.a₁ : (Inact K)⟦X⟧) ((1:ℝ)*μ) := by simpa using h₁
  exact fun u v w => term_bound h₀' h₁' h₂ u v w m 0

variable [CompleteSpace K]

theorem scaled_bound (h₀ : Bounded (a.a₀ : (Inact K)⟦X⟧) (ρ^2*η))
    (h₁ : Bounded (a.a₁ : (Inact K)⟦X⟧) (ρ*μ))
    (h₂ : Bounded (a.a₂ : (Inact K)⟦X⟧) μ) : Bound a (L K) ρ μ η :=
  fun u v w => norm_L_le (term_bound h₀ h₁ h₂ u v w)

theorem bound (h₀ : Bounded (a.a₀ : (Inact K)⟦X⟧) η)
    (h₁ : Bounded (a.a₁ : (Inact K)⟦X⟧) μ)
    (h₂ : Bounded (a.a₂ : (Inact K)⟦X⟧) μ) : Bound a (L K) 1 μ η :=
  scaled_bound (by simpa using h₀) (by simpa using h₁) h₂

theorem interchange (hμ : 0 ≤ μ) (hμ' : μ < 1)
    (h₀ : Bounded (a.a₀ : (Inact K)⟦X⟧) 1)
    (h₁ : Bounded (a.a₁ : (Inact K)⟦X⟧) μ)
    (h₂ : Bounded (a.a₂ : (Inact K)⟦X⟧) μ) (k : ℕ) :
    (∑' m, ∑' h, (catalan (k/2+h) : K) * entry (term a k h) m) =
    ∑' h, (catalan (k/2+h) : K) * L K (term a k h) := by
  apply geometric_interchange hμ hμ'
  · intro m h
    have hrow := (entry_bound h₀ h₁ h₂ m).geometric
      zero_le_one hμ hμ'.le zero_le_one le_rfl k h
    rw [lowerRow] at hrow
    dsimp only at hrow
    rw [show k/2+1+h-1=k/2+h by omega,one_pow,one_mul] at hrow
    exact hrow
  · intro h
    exact (L_sum (f := term a k h)).mul_left (catalan (k/2+h) : K)

end Turns.ReversalMoment.Analytic
