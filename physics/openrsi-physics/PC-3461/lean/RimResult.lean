import RimInterior

/- A local smooth sphere lift at every point in the original horizon.
This includes both entire singular circles, for any lens label. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Bridge.Built
open LensTorus PC3461.Action PC3461.Field Walk Orbit Rim
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

theorem sphere [T2Space H] [ContinuousVAdd Torus H] {a : Field.Data H} {d : Line.Model H}
    {k : Walk.Track a d} {Λ : ℝ} (o : Built k Λ) (p : H) :
    ∃ f : Action.T → Global.S3, ContDiffAt ℝ ∞ (fun x => (f x).val) 0 ∧
      ∀ᶠ x in 𝓝 0, Global.orbit o.u (f x) = o.φ (a.coord p x) := by
  suffices h : o.Lift p 0 by simpa only [Lift,zero_vadd] using h
  obtain ⟨t,ht,w,e⟩ : ∃ t ∈ Icc 0 k.L, ∃ w : Torus, w +ᵥ k.path t=p := by
    refine ⟨_,k.ran (d.σ p),(d.quotient.fibers _ _).mp ?_⟩
    rw [k.project,k.back]
  by_cases l : t=0
  · subst t
    obtain ⟨q,b,Q,s,u,path⟩ := o.g.left
    have lift := o.axis_lift (l:=true) u o.g.i.left.axis o.signed₁ path
    have y : k.path 0 = s +ᵥ q := by
      simpa [Data.coord,(a.action.chart q).center] using path.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
    exact o.transport lift (t:=w+s) (by rw [add_vadd,←y,e])
  by_cases r : t=k.L
  · subst t
    obtain ⟨q,b,Q,s,u,path⟩ := o.g.right
    have lift := o.axis_lift (l:=false) u o.g.i.right.axis o.signed₂ path
    have y : k.path k.L = s +ᵥ q := by
      simpa [Data.coord,(a.action.chart q).center,Track.raw] using
        path.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
    exact o.transport lift (t:=w+s) (by rw [add_vadd,←y,e])
  exact o.transport (o.regular_lift ⟨lt_of_le_of_ne ht.1 (Ne.symm l),lt_of_le_of_ne ht.2 r⟩) e

#print axioms sphere
end PC3461.Bridge.Built
end
