import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Large scaled fields

The lower bound on the limiting pressure drop approaches log(2)/A
as the scaled field grows. Only the lower bound is sent to the limit.
-/

namespace Ising3D.Per
open Filter
open scoped Topology

theorem scale_tail {A B q : ℝ} {G : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hq : 0 < q)
    (hb : ∀ t : ℝ, 0 ≤ t →
      1 / A * Real.log (2 / (1 + Real.exp (-(A * (B * t^q))))) ≤ G t) :
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 ≤ t ∧ Real.log 2 / A - ε ≤ G t := by
  have hdecay : Tendsto (fun t : ℝ => 1 + Real.exp (-(A * (B * t^q))))
      atTop (𝓝 1) := by
    have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (((tendsto_rpow_atTop hq).const_mul_atTop hB).const_mul_atTop hA))
    simpa only [Function.comp_def, add_zero] using ht.const_add 1
  have hc : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hlim := ((hc.div hdecay one_ne_zero).log (by positivity)).const_mul (1/A)
  rw [div_one, div_mul_eq_mul_div, one_mul] at hlim
  intro ε hε
  obtain ⟨t, ht, ht'⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      (hlim.eventually_const_lt (sub_lt_self _ hε))).exists
  exact ⟨t, ht, ht'.le.trans (hb t ht)⟩

end Ising3D.Per
