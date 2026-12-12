import AdSPaths

/- Convert a flux equation to a path fixed-point equation without a
singularity at the axis. The path denominator is the average of Q'. -/
open Set
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSPaths

local notation "I" => Icc (0:ℝ) 1

private theorem evaluate {f g : ℝ → ℝ} {b : Path} {x : ℝ}
    (hb : Tracks b g x) (d : ∀ t ∈ I, HasDerivAt f (g (t*x)) (t*x)) (s : I) :
    f (s.val*x) = f 0 + s.val*x*(avg b s) := by
  have c : Continuous (fun t : I => f (t.val*x)) := by
    rw [continuous_iff_continuousAt]
    exact fun t => (d _ t.property).continuousAt.comp
      (f := fun u : I => u.val*x) (by fun_prop)
  let a : Path := ⟨_,c⟩
  exact primitive (a := a) (fun _ => rfl) hb d s

/-- For A = G or A = P, averaging expresses A' through the average of
the logarithmic source and the average of Q'. At the origin the product
rule gives the same identity, with no division by the parameter. -/
theorem flux {A Q H : ℝ → ℝ} {a r h : Path} {x : ℝ}
    (nx : x ≠ 0) (q0 : Q 0 = 0) (ta : Tracks a A x) (tr : Tracks r (deriv Q) x)
    (th : Tracks h H x) (pa : ∀ s, a s ≠ 0) (pr : IsUnit (avg r))
    (qa : ∀ s ∈ I, AnalyticAt ℝ Q (s*x)) (aa : ∀ s ∈ I, AnalyticAt ℝ A (s*x))
    (dh : ∀ s ∈ I, HasDerivAt (fun y => Q y * (deriv A y / A y)) (H (s*x)) (s*x))
    (s : I) : a s = A 0 + s.val*x*(avg (a * avg h * Ring.inverse (avg r)) s) := by
  have dq (t : ℝ) (ht : t ∈ I) := (qa t ht).differentiableAt.hasDerivAt
  refine primitive (g := deriv A) ta ?_ (fun t ht => (aa t ht).differentiableAt.hasDerivAt) s
  intro t
  have at0 : A (t.val*x) ≠ 0 := by rw [← ta]; exact pa t
  have eq : deriv A (t.val*x) * avg r t = a t * avg h t := by
    rw [ta]
    by_cases ht : t.val = 0
    · have az := aa _ t.property
      have dlog := (az.deriv.div az at0).differentiableAt.hasDerivAt
      have source := (dh _ t.property).unique ((dq _ t.property).fun_mul dlog)
      have vanish : Q (t.val*x) = 0 := by rw [ht, zero_mul, q0]
      rw [vanish, zero_mul, add_zero] at source
      rw [avg_zero r t ht, avg_zero h t ht, tr, th, source]
      field_simp
    · have qe := evaluate tr dq t
      have he := evaluate th dh t
      rw [q0, zero_add] at qe
      rw [q0, zero_mul, zero_add, qe] at he
      have same : avg r t * (deriv A (t.val*x) / A (t.val*x)) = avg h t := by
        rw [mul_assoc] at he
        exact mul_left_cancel₀ (mul_ne_zero ht nx) he
      rw [← same]
      field_simp
  have inv : avg r t * Ring.inverse (avg r) t = 1 :=
    ContinuousMap.congr_fun (Ring.mul_inverse_cancel _ pr) t
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, ← eq, mul_assoc, inv, mul_one]

#print axioms flux
end PC3461.AdSPaths
end
