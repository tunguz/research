import DoroPilot.D4Vectors

/-!
# Transitivity of the split D₄ root transformations on norm-one vectors

Elimination first produces a unit first coordinate. The other three top
coordinates can then be cleared, followed by the three bottom coordinates
paired with them. The value of the norm determines the last entry.
-/

namespace Doro.D4

variable {F : Type*} [Field F]

/-- Every invariant predicate containing the identity vector contains the
whole norm-one quadric, over any field. -/
theorem transitive_on_unit (x : Vector F) (hx : form x = 1)
    (P : Vector F → Prop) (hb : P base)
    (hs : ∀ (i j : Fin 8) (t : F) (v : Vector F), P v → P (step i j t v)) : P x := by
  have back (i j : Fin 8) (t : F) (v : Vector F) (h : P (step i j t v)) : P v := by
    have h' := hs i j (-t) _ h
    simpa only [step_add, neg_add_cancel, step_zero] using h'
  have unitPivot (v : Vector F) (hn : form v = 1) (h0 : v 0 = 1) : P v := by
    let u := step 3 0 (-(v 3)) (step 2 0 (-(v 2)) (step 1 0 (-(v 1)) v))
    let w := step 7 0 (-(v 7)) (step 6 0 (-(v 6)) (step 5 0 (-(v 5)) u))
    have eq : w = base := by
      funext k
      fin_cases k <;> norm_num [w,u, step, base, mate, Fin.reduceFinMk, h0]
      simpa [form, h0] using hn
    have hw : P w := eq ▸ hb
    exact back _ _ _ _ (back _ _ _ _ (back _ _ _ _ (back _ _ _ _ (back _ _ _ _
      (back _ _ _ _ hw)))))
  have nonzeroPivot (v : Vector F) (hn : form v = 1) (h0 : v 0 ≠ 0) : P v := by
    let u := step 1 0 ((1-v 1) / v 0) v
    have hu : u 1 = 1 := by
      norm_num [u,step,mate, Fin.reduceFinMk, div_mul_cancel₀ _ h0]
    let w := step 0 1 (1 - u 0) u
    have hw : w 0 = 1 := by norm_num [w,step,mate, Fin.reduceFinMk,hu]
    have hn' : form w = 1 := by simpa only [w,u,form_step] using hn
    exact back 1 0 _ _ (back 0 1 _ _ (unitPivot w hn' hw))
  by_cases h0 : x 0 = 0
  · have promote (j : Fin 8) (hj : j.val % 4 ≠ 0) (hz : x j ≠ 0) : P x := by
      have he : step 0 j 1 x 0 = x j := by simp [step, h0, Ne.symm hj]
      exact back 0 j 1 x (nonzeroPivot _ ((form_step 0 j 1 x).trans hx) (he ▸ hz))
    by_cases h1 : x 1 = 0
    · by_cases h2 : x 2 = 0
      · apply promote 3 (by decide)
        intro h3
        simp [form,h0,h1,h2,h3] at hx
      · exact promote 2 (by decide) h2
    · exact promote 1 (by decide) h1
  · exact nonzeroPivot x hx h0

end Doro.D4
