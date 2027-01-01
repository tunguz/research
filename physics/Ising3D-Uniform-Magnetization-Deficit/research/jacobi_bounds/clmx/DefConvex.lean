import DefCone

/-! A tangent bound for a finite exponential sum with a signed observable. -/

namespace Ising3D.Per

/-- Differentiating inserts another factor of the field observable. The moment
criterion thus gives a nonnegative value and slope at zero and a nondecreasing
slope on the positive half-line. -/
theorem good_linear {Ω I : Type} [Fintype Ω] {g : I → Ω → ℝ}
    (hm : ∀ l : List I, 0 ≤ ∑ σ, (l.map (fun i => g i σ)).prod)
    {E S D : Ω → ℝ} (he : Good g E) (hs : Good g S) (hd : Good g D)
    (h : ℝ) (hh : 0 ≤ h) :
    let j := fun t : ℝ => ∑ σ, Real.exp (E σ + t * S σ) * D σ
    0 ≤ deriv j 0 ∧ h * deriv j 0 ≤ j h := by
  let J := fun (F : Ω → ℝ) (t : ℝ) => ∑ σ, Real.exp (E σ + t * S σ) * F σ
  have hJ (F : Ω → ℝ) (t : ℝ) : HasDerivAt (J F) (J (S * F) t) t := by
    unfold J
    refine HasDerivAt.fun_sum fun σ _ => ?_
    simpa only [one_mul, mul_assoc, Pi.mul_apply] using
      ((((hasDerivAt_id' t).mul_const (S σ)).const_add (E σ)).exp.mul_const (F σ))
  have diff (F : Ω → ℝ) : Differentiable ℝ (J F) :=
    fun t => (hJ F t).differentiableAt
  have pos {F : Ω → ℝ} (hf : Good g F) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ J F t :=
    ((he.add ((Good.const g ht).mul hs)).exp.mul hf).nonneg hm
  have mono : MonotoneOn (J (S * D)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (diff _).continuous.continuousOn
      (diff _).differentiableOn fun t ht => ?_
    rw [(hJ _ t).deriv]
    exact pos (hs.mul (hs.mul hd)) (interior_subset ht)
  change 0 ≤ deriv (J D) 0 ∧ h * deriv (J D) 0 ≤ J D h
  rw [(hJ D 0).deriv]
  refine ⟨pos (hs.mul hd) le_rfl, ?_⟩
  have slope : ∀ t ∈ interior (Set.Ici (0 : ℝ)), J (S * D) 0 ≤ deriv (J D) t := by
    intro t ht
    rw [(hJ D t).deriv]
    exact mono (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (Set.mem_Ici.mp (interior_subset ht))
  have bound := (convex_Ici _).mul_sub_le_image_sub_of_le_deriv
    (diff D).continuous.continuousOn (diff D).differentiableOn slope
    0 (Set.mem_Ici.mpr le_rfl) h (Set.mem_Ici.mpr hh) hh
  rw [sub_zero, mul_comm] at bound
  exact bound.trans (sub_le_self _ (pos hd le_rfl))

end Ising3D.Per
