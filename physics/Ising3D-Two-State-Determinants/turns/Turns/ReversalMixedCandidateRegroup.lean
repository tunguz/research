import Turns.ReversalDecayWeights

/-!
# Regrouping the four candidate parameters by their total degree

The common scale gives a geometric bound on the entire family, before
summation in any of the four directions. Thus summing along the formal
diagonal and evaluating the deformation first give the same result.
-/

namespace Turns.ReversalMixed.Match
open Finset Filter Topology

private abbrev Layer (n : ℕ) :=
  Σ i : antidiagonal n, Σ a : antidiagonal i.val.2, ↥(antidiagonal a.val.2)

private def regroupEquiv : (Σ n, Layer n) ≃ (ℕ × ℕ × ℕ) × ℕ where
  toFun s := ((s.2.2.1.val.1, s.2.2.2.val.2, s.2.2.2.val.1), s.2.1.val.1)
  invFun := fun ⟨⟨a,c,b⟩,p⟩ =>
    ⟨p + (a + (b + c)), ⟨(p,a + (b+c)), mem_antidiagonal.mpr rfl⟩,
      ⟨(a,b+c), mem_antidiagonal.mpr rfl⟩, ⟨(b,c), mem_antidiagonal.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨n,⟨⟨p,j⟩,hp⟩,⟨⟨a,k⟩,ha⟩,⟨⟨b,c⟩,hb⟩⟩
    have e₁ : p+j = n := mem_antidiagonal.mp hp
    have e₂ : a+k = j := mem_antidiagonal.mp ha
    have e₃ : b+c = k := mem_antidiagonal.mp hb
    subst n j k
    rfl
  right_inv := by rintro ⟨⟨a,c,b⟩,p⟩; rfl

theorem regroup_four {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (F : ℕ → ℕ → ℕ → ℕ → K) (t : K) (ht : ‖t‖ < 1)
    (hF : ∀ p a b c, ‖F p a b c‖ ≤ ‖t‖ ^ (p + (a + (b+c))))
    {G : ℕ × ℕ × ℕ → K} (hG : ∀ a b c, HasSum (fun p => F p a b c) (G (a,c,b)))
    {L : K} (hL : HasSum (fun n : ℕ => ∑ i ∈ antidiagonal n,
      ∑ a ∈ antidiagonal i.2, ∑ b ∈ antidiagonal a.2, F i.1 a.1 b.1 b.2) L) :
    HasSum G L := by
  let f : (ℕ × ℕ × ℕ) × ℕ → K := fun x => F x.2 x.1.1 x.1.2.2 x.1.2.1
  have hs : Summable f := by
    apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he ht
    refine eventually_cofinite.mpr ((Set.finite_Iic ((N,N,N),N)).subset ?_)
    rintro ⟨⟨a,c,b⟩,p⟩ h
    change ¬dist (F p a b c) 0 < ε at h
    rw [dist_zero_right] at h
    have hj : p + (a + (b+c)) < N := by
      by_contra! hh
      exact h ((hF p a b c).trans_lt ((pow_le_pow_of_le_one (norm_nonneg _) ht.le hh).trans_lt hN))
    exact ⟨⟨show a ≤ N by omega, show c ≤ N by omega, show b ≤ N by omega⟩, show p ≤ N by omega⟩
  have h : HasSum f L := by
    apply regroupEquiv.hasSum_iff.mp
    refine hL.sigma_of_hasSum ?_ (regroupEquiv.summable_iff.mpr hs)
    intro n
    convert hasSum_fintype (fun s : Layer n =>
      F s.1.val.1 s.2.1.val.1 s.2.2.val.1 s.2.2.val.2) using 1
    · rfl
    · unfold Layer
      rw [Fintype.sum_sigma, ← sum_finset_coe]
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sigma, ← sum_finset_coe]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_finset_coe]
      rfl
  exact h.prod_fiberwise (fun x => hG x.1 x.2.2 x.2.1)

end Turns.ReversalMixed.Match
