import GlobalFrame

/- For a nonconstant warp the radial differential is fixed even at
critical points. The proof uses density, surjectivity on the vertical
space and orthogonality, without prescribing the image of a torus. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSTwist

variable {a b : Space} {s : Set E} {f : E → E} {x : E} {c j : ℝ}

def Varying (a : Space) : Prop := ¬ ∃ m, ∀ x ∈ I, a.G x = m

def liftX (x : E) (t : ℝ) := x + (t-X x) • radial

@[simp] theorem lift_here (x : E) : liftX x (X x) = x := by simp [liftX]

@[simp] theorem lift_x (x : E) (t : ℝ) : X (liftX x t) = t := by
  change ξ (x + (t-ξ x) • radial) = t
  simp [show ξ radial = 1 from rfl]

theorem lift_mem (op : IsOpen s) (hx : x ∈ s) :
    ∀ᶠ t in 𝓝 (X x), liftX x t ∈ s := by
  have hc : ContinuousAt (liftX x) (X x) := by unfold liftX; fun_prop
  exact hc.eventually (op.eventually_mem (by simpa using hx : liftX x (X x) ∈ s))

theorem dense (h : Rel a b s f) (vary : Varying a) :
    s ⊆ closure {x ∈ s | deriv a.G (X x) ≠ 0} := by
  intro x hx
  by_contra hn
  let t := s \ closure {x ∈ s | deriv a.G (X x) ≠ 0}
  have sub := lift_mem (x := x) (s := t) (h.dom.sdiff isClosed_closure) ⟨hx,hn⟩
  obtain ⟨l,r,⟨hl,hr⟩,all⟩ := mem_nhds_iff_exists_Ioo_subset.mp sub
  have hit (u) (hu : u ∈ Ioo l r) : u ∈ J ∧ deriv a.G u = 0 := by
    obtain ⟨hu',ex⟩ := all hu
    refine ⟨by simpa using h.left _ hu', ?_⟩
    by_contra ne
    apply ex
    exact subset_closure ⟨hu', by simpa using ne⟩
  have flat : ∀ᶠ y in 𝓝 (X x), a.G y = a.G (X x) := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (PositiveReduction.dif a.model.cg (hit u hu).1).differentiableAt.differentiableWithinAt)
      (fun u hu => (hit u hu).2) hy ⟨hl,hr⟩
  have hom := homogeneous a.model (h.left x hx) flat
  exact vary ⟨a.G (X x), fun y hy => (hom.2 y hy).1⟩

def slope (f : E → E) (x : E) := ξ (D f x radial)

private theorem regular_component (h : Rel a b s f) (hx : x ∈ s)
    (nz : deriv a.G (X x) ≠ 0) (u : E) : ξ (D f x u) = slope f x * ξ u := by
  have eq (w : E) :
      (deriv b.G (X (f x)) / b.chart.G (f x)) * ξ (D f x w) =
      (deriv a.G (X x) / a.chart.G x) * ξ w := by
    have l := h.log hx w
    simp only [logPart, b.dx (h.right _ hx), a.dx (h.left _ hx)] at l
    simpa only [div_mul_eq_mul_div] using l
  have e := eq radial
  rw [show ξ radial = 1 from rfl,mul_one] at e
  have hn := left_ne_zero_of_mul (e.trans_ne (div_ne_zero nz (h.src _ hx).pos.ne'))
  apply mul_left_cancel₀ hn
  rw [eq,← mul_assoc,slope,e]

theorem Rel.component (h : Rel a b s f) (vary : Varying a) (hx : x ∈ s) (u : E) :
    ξ (D f x u) = slope f x * ξ u := by
  have ct (z : E) : ContinuousOn (fun y => ξ (D f y z)) s :=
    ξ.continuous.comp_continuousOn (fun _ hy =>
      ((h.d2 hy).continuousAt.clm_apply continuousAt_const).continuousWithinAt)
  have eq : EqOn (fun y => ξ (D f y u)) (fun y => slope f y * ξ u)
      {y ∈ s | deriv a.G (X y) ≠ 0} :=
    fun _ hy => regular_component h hy.1 hy.2 u
  exact eq.of_subset_closure (ct u) ((ct radial).mul continuousOn_const)
    (fun _ hy => hy.1) (dense h vary) hx

theorem Space.area_pos (a : Space) (hx : X x ∈ J) :
    0 < a.Q (X x) / a.G (X x) :=
  div_pos (a.model.pq _ hx) (a.model.pg _ (Ioo_subset_Icc_self hx))

theorem Space.rad (a : Space) (x : E) {u : E} (hu : u ∈ V) :
    a.chart.g x radial u = ξ u / (a.Q (X x)/a.G (X x)) := by
  rw [a.metric.vertical _ _ radial_v _ hu]
  simp only [show X radial = 1 from rfl,show α radial = 0 from rfl,
    show β radial = 0 from rfl,mul_zero,zero_mul,add_zero,one_mul]
  rfl

theorem Rel.nonzero (h : Rel a b s f) (vary : Varying a) (hx : x ∈ s) :
    slope f x ≠ 0 := by
  obtain ⟨u,hu⟩ := (h.bij x hx).2 radial
  have eq := h.component vary hx u
  rw [hu,show ξ radial = 1 from rfl] at eq
  exact left_ne_zero_of_mul (eq.symm.trans_ne one_ne_zero)

theorem Rel.radial (h : Rel a b s f) (vary : Varying a) (hx : x ∈ s) :
    D f x AdSTwist.radial = slope f x • AdSTwist.radial := by
  let w := D f x AdSTwist.radial - slope f x • AdSTwist.radial
  have hw : w ∈ V := V.sub_mem (h.vert x hx _ radial_v) (V.smul_mem _ radial_v)
  have xw : ξ w = 0 := by simp [w,show ξ AdSTwist.radial = 1 from rfl,slope]
  obtain ⟨z,hz,hit⟩ := h.onto hx w hw
  have xz : ξ z = 0 := by
    have eq := h.component vary hx z
    rw [hit,xw] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (h.nonzero vary hx)
  have zero : b.chart.g (f x) (D f x AdSTwist.radial) w = 0 := by
    rw [← hit,← h.met x hx,a.rad x hz,xz,zero_div]
  have flat : b.chart.g (f x) w w = 0 := by
    have e : b.chart.g (f x) w w =
        b.chart.g (f x) (D f x AdSTwist.radial) w -
        slope f x * b.chart.g (f x) AdSTwist.radial w := by
      simp only [w,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    rw [e,zero,b.rad _ hw,xw,zero_div,mul_zero,sub_zero]
  exact sub_eq_zero.mp (by
    by_contra hn
    exact ((h.tgt x hx).vp w hw hn).ne' flat)

theorem Rel.areaEq (h : Rel a b s f) (vary : Varying a) (hx : x ∈ s) :
    b.Q (X (f x))/b.G (X (f x)) = slope f x ^ 2 * (a.Q (X x)/a.G (X x)) := by
  have met := h.met x hx AdSTwist.radial AdSTwist.radial
  simp only [h.radial vary hx,map_smul,LinearMap.smul_apply,smul_eq_mul,a.rad x radial_v,
    b.rad _ radial_v,show ξ AdSTwist.radial = 1 from rfl] at met
  have aa := a.area_pos (h.left x hx)
  have ab := b.area_pos (h.right x hx)
  rw [← mul_assoc,← sq, ← mul_div_assoc, mul_one,div_eq_div_iff aa.ne' ab.ne',
    one_mul] at met
  exact met

#print axioms dense
#print axioms Rel.component
#print axioms Rel.radial
#print axioms Rel.areaEq
end PC3461.Global
end
