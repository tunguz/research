import FieldOrthogonal

/- Smooth local angular and radial coordinates of a second transverse curve. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {p q : H} {u v n : T} {t : Torus}
variable {x : Domain} {s z : ℝ} {m : T}

theorem inverse_mapping {f : Domain → T} (c : ContDiffAt ℝ ∞ f x)
    (b : Function.Bijective (fderiv ℝ f x)) :
    ∃ g : T → Domain, g (f x) = x ∧ ContDiffAt ℝ ∞ g (f x) ∧
      (∀ᶠ w in 𝓝 (f x), f (g w) = w) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y := by
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x) (LinearMap.ker_eq_bot.mpr b.1)
    (LinearMap.range_eq_top.mpr b.2)
  have d : HasFDerivAt f A.toContinuousLinearMap x := (c.differentiableAt (by simp)).hasFDerivAt
  have s := c.hasStrictFDerivAt' d (by simp)
  exact ⟨_,c.localInverse_apply_image d (by simp),c.to_localInverse d (by simp),
    s.eventually_right_inverse,s.eventually_left_inverse⟩

variable [ContinuousVAdd Torus H]

theorem rel_near (e : Rel a p q (x.2 • n) v (t+LensLattice.reduce x.1)) :
    ∀ᶠ y in 𝓝 x, Rel a p q (y.2 • n) (sweep a p q n t y) (t+LensLattice.reduce y.1) := by
  have d : ContinuousAt (fun y : Domain => y.2 • n) x := by fun_prop
  have c : ContinuousAt (fun y : Domain =>
      (t+LensLattice.reduce y.1) +ᵥ a.coord p (y.2 • n)) x :=
    (continuous_const.add (reduce_cont.comp continuous_fst)).continuousAt.vadd
      (((a.coord p).continuousAt e.source).comp (f:=fun y : Domain => y.2 • n) d)
  filter_upwards [d.eventually ((a.coord p).open_source.eventually_mem e.source),
    c.eventually ((a.coord q).open_target.eventually_mem e.hit)]
    with y h l using relates h l

variable [T2Space H]

theorem coordinates (h : Straight a p n z) (e : Rel a p q (z • n) (s • m) t) :
    ∃ g : ℝ → Domain, g s=(0,z) ∧ ContDiffAt ℝ ∞ g s ∧
      ∀ᶠ y in 𝓝 s, Rel a p q ((g y).2 • n) (y • m) (t+LensLattice.reduce (g y).1) := by
  let x : Domain := (0,z)
  have e' : Rel a p q (x.2 • n) (s • m) (t+LensLattice.reduce x.1) := by
    simpa [x] using e
  obtain ⟨f,eq,c,r,_⟩ := inverse_mapping (smooth_sweep e') (onto h.self_of_nhds e')
  have im : sweep a p q n t x = s • m := e'.at_point
  rw [im] at eq c r
  let l (y : ℝ) := y • m
  have cl : ContDiffAt ℝ ∞ l s := by unfold l; fun_prop
  have b := c.comp (f:=l) s cl
  refine ⟨f ∘ l,eq,b,?_⟩
  have j : Tendsto (f ∘ l) (𝓝 s) (𝓝 x) := by
    simpa only [Function.comp_apply,show f (l s) = x from eq] using b.continuousAt.tendsto
  filter_upwards [j.eventually (rel_near e'),cl.continuousAt.eventually r] with y hy hy'
  rwa [show y • m = sweep a p q n t ((f ∘ l) y) from hy'.symm]

#print axioms inverse_mapping
#print axioms rel_near
#print axioms coordinates
end PC3461.Field
end
