import WalkArc

/- The local sections cover a neighborhood even at one-sided ends, where distance has forced sign. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Walk
open LensTorus PC3461.Action Polar PC3461.Field Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

variable {a : Data H} {d : Line.Model H} {f g : Segment → ℝ × H} {x y : Segment}
variable {p : H} {n : T} {l r b z : ℝ}

theorem at_zero (a : Data H) (d : Line.Model H) (p : H) (n : T) :
    radial a d p n 0 = d.σ p := by simp [radial,Data.coord,(a.action.chart p).center]

theorem Arc.inner (h : Arc a d p n l r) (lo : l<0) (hi : 0<r) :
    ∃ f, ∀ᶠ y in 𝓝 (d.σ p), Local a d f y := by
  apply h.parametrization
  rw [← at_zero a d p n]
  have i := lo.trans hi
  have u := left_mem_Icc.mpr i.le
  have w := right_mem_Icc.mpr i.le
  rcases h.projection.strictMonoOn_of_injOn_Icc' i.le h.inj with m|m
  · exact mem_of_superset (Icc_mem_nhds (m u h.zero lo) (m h.zero w hi))
      (intermediate_value_Icc i.le h.projection)
  exact mem_of_superset (Icc_mem_nhds (m h.zero w hi) (m u h.zero lo))
    (intermediate_value_Icc' i.le h.projection)

theorem end_test {φ : ℝ → Segment} (hi : 0<r) (ep : φ 0=left ∨ φ 0=right)
    (w : Sign φ 0 r b) :
    (φ 0=left ∧ b=1) ∨ (φ 0=right ∧ b= -1) := by
  have i := left_mem_Icc.mpr hi.le
  have j := right_mem_Icc.mpr hi.le
  rcases w with ⟨f,w⟩|⟨f,w⟩
  · exact Or.inl ⟨ep.resolve_right (fun q => (w i j hi).not_ge
      (q.symm ▸ (show φ r ≤ right from (φ r).property.2))),f⟩
  exact Or.inr ⟨ep.resolve_left (fun q => (w i j hi).not_ge
    (q.symm ▸ (show left ≤ φ r from (φ r).property.1))),f⟩

theorem Arc.outer (h : Arc a d p n 0 r) (hi : 0<r) (ep : d.σ p=left ∨ d.σ p=right) :
    ∃ f, ∀ᶠ y in 𝓝 (d.σ p), Local a d f y := by
  apply h.parametrization
  rw [← at_zero a d p n] at ep ⊢
  let φ := radial a d p n
  have j := right_mem_Icc.mpr hi.le
  rcases h.projection.strictMonoOn_of_injOn_Icc' hi.le h.inj with m|m
  · have w := m h.zero j hi
    refine mem_of_superset (gt_mem_nhds w) (fun x hx => intermediate_value_Icc hi.le
      h.projection ⟨?_,le_of_lt hx⟩)
    rcases ep with e|e
    · rw [e]; exact x.property.1
    exact ((not_le_of_gt w) (e.symm ▸ (show φ r ≤ right from (φ r).property.2))).elim
  have w := m h.zero j hi
  refine mem_of_superset (lt_mem_nhds w) (fun x hx => intermediate_value_Icc' hi.le
    h.projection ⟨le_of_lt hx,?_⟩)
  rcases ep with e|e
  · exact ((not_le_of_gt w) (e.symm ▸ (show left ≤ φ r from (φ r).property.1))).elim
  rw [e]; exact x.property.2

#print axioms at_zero
#print axioms Arc.inner
#print axioms end_test
#print axioms Arc.outer
end PC3461.Walk
end
