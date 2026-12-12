import WalkPrincipal
import RadialSpin

/- The rays at the ends carry the primitive weight-one coordinates of the actual action. -/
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

variable [T2Space H] [ContinuousVAdd Torus H]

theorem axis_piece (a : Data H) (d : Line.Model H) (p : H) {w : Frame} {P Q : Rod}
    (e : Axis (a.action.chart p) w P Q) (ep : d.σ p=left ∨ d.σ p=right) :
    ∃ g, ∀ᶠ y in 𝓝 (d.σ p), Local a d g y := by
  obtain ⟨r,k⟩ := e.tubular
  have ang (t : ℝ) : Action.disk w (↑t) = t • w.f := by
    change w.combine (0,↑t) = _
    simp [Frame.combine_eq]
  have src (t : ℝ) (ht : t ∈ Icc 0 (r/2)) : (t:ℂ) ∈ Metric.ball 0 r := by
    simp [Metric.mem_ball,Real.norm_eq_abs,abs_of_nonneg ht.1]
    linarith [k.pos,ht.2]
  have on (t : ℝ) (ht : t ∈ Icc 0 (r/2)) : t • w.f ∈ (a.coord p).source := by
    rw [← ang]
    exact k.source (src _ ht)
  have inj : InjOn (radial a d p w.f) (Icc 0 (r/2)) := by
    intro x hx y hy eq
    obtain ⟨t,ht⟩ := (d.quotient.fibers (a.coord p (x • w.f)) (a.coord p (y • w.f))).mp eq
    rw [← ang,← ang] at ht
    obtain ⟨s,_,hs⟩ := e.compare k (src x hx) (src y hy) ht
    simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg hy.1] using congrArg norm hs
  have fr (x : ℝ) (hx : x ∈ Ioo 0 (r/2)) : Line.FreeAt (a.coord p (x • w.f)) := by
    rw [← ang]
    intro t ht
    have m := src _ (Ioo_subset_Icc_self hx)
    obtain ⟨s,rfl,hs⟩ := e.compare k m m ht
    have j : (s.toCircle:ℂ)=1 :=
      mul_right_cancel₀ (show (x:ℂ)≠0 by exact_mod_cast hx.1.ne') (hs.trans (one_mul _).symm)
    have z : s=0 := toCircle_inj (by simp [j])
    simp [z,circle]
  have b : Icc (0:ℝ) (r/4) ⊆ Icc 0 (r/2) := Icc_subset_Icc le_rfl (by linarith [k.pos])
  have l : 0<r/4 := by linarith [k.pos]
  have c : Arc a d p w.f 0 (r/4) := by
    refine ⟨left_mem_Icc.mpr l.le,fun _ h => on _ (b h),inj.mono b,?_⟩
    intro u hu z hz
    rcases hz.1.eq_or_lt with f|f
    · subst z
      have i := end_test l (φ:=radial a d p w.f) (by rwa [at_zero]) hu
      exact Or.inr ⟨i,rfl,w,P,Q,e,rfl⟩
    have m : z ∈ Ioo 0 (r/2) := ⟨f,by linarith [k.pos,hz.2]⟩
    exact interior_good w.ff (velocity_axis e) (left_mem_Icc.mpr (half_pos k.pos).le)
      on fr (inj.mono Ioo_subset_Icc_self) m
  exact c.outer l ep

theorem pieces [PreconnectedSpace H] (a : Data H) (d : Line.Model H) (x : Segment) :
    ∃ g, ∀ᶠ y in 𝓝 x, Local a d g y := by
  obtain ⟨p,rfl⟩ := d.quotient.topology.surjective x
  by_cases h : (d.σ p).val = -1 ∨ (d.σ p).val = 1
  · obtain ⟨w,P,Q,e⟩ := singular a d p h
    exact axis_piece a d p e (h.imp (fun i => Subtype.ext i) (fun i => Subtype.ext i))
  exact principal_piece a d p (d.free p ⟨(d.σ p).property.1.lt_of_ne fun e => h (Or.inl e.symm),
    (d.σ p).property.2.lt_of_ne fun e => h (Or.inr e)⟩)

#print axioms axis_piece
#print axioms pieces
end PC3461.Walk
end
