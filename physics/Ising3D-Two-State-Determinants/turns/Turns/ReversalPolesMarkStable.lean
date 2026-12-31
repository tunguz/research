import Turns.ReversalPolesMarkRadius
import Turns.ReversalStraightMarkWindowData

/-!
# Stabilization of the marked logarithm

For a parameter monomial d, truncating one step beyond its ordinary
total degree is sufficient for every Laurent coefficient simultaneously.
This is an exact finite comparison, with a uniform bound independent of
the observed moment order.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection

theorem row_diff_mem (K : Type*) [Field K] {N n t : ℕ}
    (hN : 0 < N) (h : N ≤ n) (ht : 3*n ≤ t) :
    row K n t - row K N (3*N) ∈ high _ N := by
  rw [← row_stable K (show 3*N ≤ t by omega) (le_refl _)]
  exact Origin.all_axes h hN ht (fun k l => Window.determinant_low K k l t)

theorem row_coeff_stable (K : Type*) [Field K] {N n t : ℕ}
    (h : N ≤ n) (ht : 3*n ≤ t) {u : Deg} (hu : deg u < N) :
    (row K n t).coeff u = (row K N (3*N)).coeff u := by
  have h₀ := high_mem.mp (row_diff_mem K (by omega) h ht) u hu
  rwa [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sub_eq_zero] at h₀

theorem row_moment_stable (K : Type*) [NormedField K] {N n t : ℕ}
    {d : Exp} (hd : (∑ i, d i) < N) (h : N ≤ n) (ht : 3*n ≤ t) (j : ℕ) :
    Infinity.moment (row K n t) d j = Infinity.moment (row K N (3*N)) d j := by
  have he := Origin.observe_zero (row_diff_mem K (by omega) h ht) hd j
  rw [map_sub,sub_eq_zero] at he
  rw [moment_eq,moment_eq]
  exact he

theorem row_stable_d (K : Type*) [NormedField K] (d : Exp) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ≥ 3*n, ∀ j,
      Infinity.moment (row K n t) d j = Infinity.moment (row K N (3*N)) d j := by
  refine ⟨(∑ i, d i)+1,fun n hn t ht j => ?_⟩
  exact row_moment_stable K (Nat.lt_succ_self _) hn ht j

end Turns.Reversal.Straight.Mark.Projection
