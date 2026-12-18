import PositiveGlobalGauge
import PositiveGlobalStatic
import CreatedScalar

/-! Start with a smooth intrinsic equation, before choosing any orbit
coordinate, scalar or orientation. Split off the static case intrinsically
in the regular orbit coordinates. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section
namespace PC3461.PositiveGlobal
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ t : ℝ} {F : H → ℝ}

/-- In proper distance the one-form is radial, h = −d log(G ∘ volume),
and the potential F obeys GF = c on the entire open cylinder. -/
def Static (k : Track a d) (F : H → ℝ) : Prop :=
  ∃ (G : ℝ → ℝ) (c : ℝ), ContDiffOn ℝ ∞ G (Icc 0 k.raw.b) ∧
    (∀ x : ℝ, 0 < G x) ∧
    ∀ t ∈ Ioo 0 k.L, k.raw.beta t = 0 ∧
      HasDerivAt (G ∘ k.raw.volume) (-(G (k.raw.volume t)) * k.raw.radial t) t ∧
      ∀ r : Torus, F (r +ᵥ k.path t) * G (k.raw.volume t) = c

theorem static_of_zero (g : k.raw.Geometry) (eq : Distance.Equation Λ k.raw)
    (pot : ∀ t ∈ Ioo 0 k.L, ∀ r : Torus, F (r +ᵥ k.path t) = Distance.coefficient Λ k.raw t)
    (hz : ∀ x ∈ Ioo 0 k.raw.b, Raw.Geometry.beta k.raw x = 0) : Static k F := by
  have l := Distance.chart g
  obtain ⟨c,hc⟩ := static_constant (((l.reduction eq).reduction g.regular g.smooth_beta)) hz
  refine ⟨g.data.gamma,c,g.smooth_gamma,g.gamma_pos,?_⟩
  intro t ht
  have hx := l.inside ht
  refine ⟨(l.form t (Ioo_subset_Icc_self ht)).trans (hz _ hx),?_,?_⟩
  · refine ((PositiveReduction.dif g.smooth_gamma hx).comp t (g.dvolume ht)).congr_deriv ?_
    have hg := (g.gamma_pos (k.raw.volume t)).ne'
    rw [← g.radial_pull ht,OrbitData.hRadial]
    field_simp
  · intro r
    rw [pot t ht r,l.coefficient_law ht Λ]
    exact hc _ hx

/-- Explicit differential staticity equations, dh = 0 and dF = F h.
The angular components of h vanish identically. -/
theorem Static.differential (hs : Static k F) (ht : t ∈ Ioo 0 k.L) (w : Torus) :
    k.raw.beta t = 0 ∧ HasDerivAt k.raw.beta 0 t ∧
    HasDerivAt (fun y => F (w +ᵥ k.path y)) (F (w +ᵥ k.path t) * k.raw.radial t) t := by
  obtain ⟨G,c,_,hp,h⟩ := hs
  obtain ⟨b,dg,f⟩ := h _ ht
  refine ⟨b,?_,?_⟩
  · apply (hasDerivAt_const t (0 : Vec)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using (h _ hy).1
  have n : (G ∘ k.raw.volume) t ≠ 0 := (hp _).ne'
  refine (((hasDerivAt_const t c).div dg n).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [← f w]
    simp only [Function.comp_apply] at n ⊢
    field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact (eq_div_iff (hp _).ne').mpr ((h _ hy).2.2 w)

variable [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {π : W → H}

/-- Sign-independent reduction. The metric atlas is normalized, the
orbit-space path constructed and the scalar recovered from (γ,h). -/
theorem dichotomy (h : Intrinsic.HorizonEquation A Λ) (cov : IsCoveringMap π)
    (surj : Function.Surjective π) :
    ∃ (a : Data H) (_ : MetricAtlas.Rechart A a) (d : Line.Model H) (k : Track a d),
      Distance.Equation Λ k.raw ∧
      (∀ t ∈ Ioo 0 k.L, ∀ r : Torus,
        Intrinsic.scalar A Λ (r +ᵥ k.path t) = Distance.coefficient Λ k.raw t) ∧
      (Static k (Intrinsic.scalar A Λ) ∨ Nonempty (Gauge k Λ)) := by
  obtain ⟨a,⟨B⟩⟩ := A.normalize
  obtain ⟨d,k,_,_,i,_,_,_,_,_,eq,pot⟩ := Intrinsic.produce B h.vacuum cov surj
  refine ⟨a,B,d,k,eq,pot,?_⟩
  by_cases hz : ∀ x ∈ Ioo 0 k.raw.b, Raw.Geometry.beta k.raw x = 0
  · exact Or.inl (static_of_zero i.geometry eq pot hz)
  exact Or.inr (rotating_gauge eq hz cov surj)

#print axioms static_of_zero
#print axioms Static.differential
#print axioms dichotomy
end PC3461.PositiveGlobal
end
