import WalkRead

/- Local equality of coefficients on entire neighborhoods of interior points. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}
namespace Track
variable (k : Track a d) {p : H} {n : T} {b t z : ℝ} {w : Torus}
local notation "I" => Icc 0 k.L
local notation "J" => Ioo 0 k.L

variable [ContinuousVAdd Torus H]

theorem evaluate
    (m : z • n ∈ (a.coord p).source)
    (e : ∀ᶠ y in 𝓝[I] t, k.path y = w +ᵥ a.coord p ((z+(y-t)*b) • n)) :
    ∀ᶠ y in 𝓝[I] t,
      (∀ i j, k.raw.H.gram y i j = a.G p ((z+(y-t)*b) • n) i j) ∧
      (∀ i, k.raw.beta y i = a.B p ((z+(y-t)*b) • n) i) ∧
      k.raw.radial y = b*a.h p ((z+(y-t)*b) • n) n := by
  let f (y : ℝ) := z+(y-t)*b
  have c : Continuous (fun y => f y • n) := by unfold f; fun_prop
  have l := (c.tendsto t).eventually ((a.coord p).open_source.eventually_mem
    (show f t • n ∈ _ by simpa [f] using m))
  have j : ∀ᶠ y in 𝓝[I] t, ∀ᶠ u in 𝓝[I] y, k.path u = w +ᵥ a.coord p (f u • n) :=
    eventually_eventually_nhdsWithin.mpr e
  filter_upwards [self_mem_nhdsWithin,l.filter_mono nhdsWithin_le_nhds,j] with y hy ly jy
  apply k.read hy (r:=f) _ ly jy
  simpa [f] using! (((hasDerivAt_id' y).sub_const t).mul_const b).const_add z

theorem inner (ht : t ∈ J) :
    ∃ (p : H) (n : T) (z b : ℝ) (w : Torus), b^2=1 ∧ Straight a p n z ∧
      (∀ᶠ y in 𝓝 t, k.path y = w +ᵥ a.coord p ((z+(y-t)*b) • n)) ∧
      ∀ᶠ y in 𝓝 t,
        (∀ i j, k.raw.H.gram y i j = a.G p ((z+(y-t)*b) • n) i j) ∧
        (∀ i, k.raw.beta y i = a.B p ((z+(y-t)*b) • n) i) ∧
        k.raw.radial y = b*a.h p ((z+(y-t)*b) • n) n := by
  obtain ⟨p,n,z,b,w,h,u,v⟩ := k.represent (Ioo_subset_Icc_self ht)
  rcases u with ⟨_,u,_⟩|⟨u,_⟩
  · have r := k.evaluate u.self_of_nhds.inside v
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at v r
    exact ⟨p,n,z,b,w,h,u,v,r⟩
  have m := k.middle ht
  rcases u with ⟨e,_⟩|⟨e,_⟩
  · rw [e] at m
    exact (lt_irrefl _ m.1).elim
  rw [e] at m
  exact (lt_irrefl _ m.2).elim

end Track

#print axioms Track.evaluate
#print axioms Track.inner
end PC3461.Walk
end
