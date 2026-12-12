import GlobalRadial

/- Orthogonality and the angular determinant determine the radial
slope. Symmetry of mixed derivatives shows that it cannot vary. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSTwist

variable {a b : Space} {s : Set E} {f : E → E} {x : E} {c j : ℝ}

def W : E := (0,0,0,0,1)
theorem wV : W ∈ V := ⟨rfl,rfl⟩
def width (f : E → E) (x : E) := η (D f x W)

theorem Space.det (a : Space) (hx : X x ∈ J) {u : E} (hu : u ∈ V) (h0 : ξ u = 0) :
    a.chart.g x e e * a.chart.g x u u - (a.chart.g x e u)^2 =
      a.Q (X x)/a.G (X x) * (η u)^2 := by
  have hp := (a.model.pp _ (Ioo_subset_Icc_self hx)).ne'
  change X u = 0 at h0
  rw [a.ee,a.metric.vertical x _ hu _ hu,a.metric.vertical x _ eV _ hu]
  simp only [show X e = 0 from rfl,show α e = 1 from rfl,show β e = 0 from rfl,
    h0,zero_mul,zero_div,zero_add,mul_zero,add_zero,mul_one,show β u = η u from rfl]
  have hg := (a.model.pg _ (Ioo_subset_Icc_self hx)).ne'
  field_simp
  ring

theorem Scaled.volume (h : Scaled a b s f c j) (vary : Varying a) (hx : x ∈ s) :
    (slope f x * (j * width f x))^2 = 1 := by
  have d := a.det (h.left x hx) wV rfl
  have e' : ξ (D f x W) = 0 := by rw [h.component vary hx,show ξ W = 0 from rfl,mul_zero]
  have d' := b.det (h.right x hx) (h.vert x hx _ wV) e'
  simp only [h.met x hx,h.bracket hx,h.fixed x hx,map_smul,LinearMap.smul_apply,
    smul_eq_mul, show η W = 1 from rfl,one_pow,mul_one] at d
  rw [h.areaEq vary hx] at d'
  apply mul_right_cancel₀ (a.area_pos (h.left x hx)).ne'
  unfold width
  linear_combination d - j^2*d'

theorem second (h : Rel a b s f) (hx : x ∈ s) (u w : E) (p : E →L[ℝ] ℝ) :
    HasDerivAt (fun t => p (D f (ray x u t) w)) (p (D₂ f x u w)) 0 := by
  simpa only [map_zero, add_zero] using proj p
    ((along (h.d2 hx) u).clm_apply (hasDerivAt_const (0:ℝ) w))

theorem radial_mixed (h : Rel a b s f) (vary : Varying a) (hx : x ∈ s)
    (p : E →L[ℝ] ℝ) (hp : p radial = 0) (u : E) :
    HasDerivAt (fun t => p (D f (ray x radial t) u)) 0 0 := by
  have de : HasDerivAt (fun t => p (D f (ray x u t) radial)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [ray_mem h.dom hx u] with t ht
    rw [h.radial vary ht,map_smul,hp,smul_zero]
  exact (second h hx radial u p).congr_deriv
    (by rw [h.symm hx]; exact (second h hx u radial p).unique de)

theorem Scaled.dSlope (h : Scaled a b s f c j) (vary : Varying a) (hx : x ∈ s) :
    HasDerivAt (fun t => slope f (ray x AdSTwist.radial t)) 0 0 := by
  have ds : HasDerivAt (fun t => slope f (ray x AdSTwist.radial t))
      (ξ (D₂ f x AdSTwist.radial AdSTwist.radial)) 0 :=
    second h.toRel hx _ _ ξ
  have dw : HasDerivAt (fun t => width f (ray x AdSTwist.radial t)) 0 0 :=
    radial_mixed h.toRel vary hx η rfl W
  have eq := ((ds.fun_mul (dw.const_mul j)).pow 2).unique
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      ((ray_mem h.dom hx AdSTwist.radial).mono (fun _ ht => h.volume vary ht)))
  have nz : slope f x * (j * width f x) ≠ 0 := by
    have e := h.volume vary hx
    exact (sq_eq_one_iff.mp e).elim (fun e => e.trans_ne one_ne_zero)
      (fun e => by rw [e]; norm_num)
  have n := right_ne_zero_of_mul nz
  simp only [ray_zero,Nat.reduceSub,pow_one,mul_zero,add_zero] at eq
  exact ds.congr_deriv ((mul_eq_zero.mp
    ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) nz))).resolve_right n)

theorem Scaled.slopeConst (h : Scaled a b s f c j) (vary : Varying a) :
    ∃ u, ∀ x ∈ s, slope f x = u := by
  have d (x) (hx : x ∈ s) : DifferentiableAt ℝ (slope f) x :=
    ξ.differentiableAt.comp x ((h.d2 hx).clm_apply (differentiableAt_const _))
  apply constant h.dom h.connected.isPreconnected d
  intro x hx u
  have dom := (h.dSlope vary hx).mul_const (ξ u)
  have h0 : HasDerivAt (fun t => ξ (D f (ray x AdSTwist.radial t) u)) 0 0 := by
    apply (dom.congr_deriv (zero_mul _)).congr_of_eventuallyEq
    filter_upwards [ray_mem h.dom hx AdSTwist.radial] with t ht
    exact h.component vary ht u
  exact (second h.toRel hx u AdSTwist.radial ξ).congr_deriv
    (by rw [h.symm hx]; exact (second h.toRel hx AdSTwist.radial u ξ).unique h0)

theorem Scaled.affine (h : Scaled a b s f c j) (vary : Varying a) :
    ∃ u v, u ≠ 0 ∧ (∀ x ∈ s, slope f x = u) ∧
      ∀ x ∈ s, X (f x) = line u v (X x) := by
  obtain ⟨u,hs⟩ := h.slopeConst vary
  have df (x) (hx : x ∈ s) := ξ.hasFDerivAt.comp x (h.df hx).hasFDerivAt
  have dg (x : E) := (u • ξ).hasFDerivAt (x := x)
  obtain ⟨v,hv⟩ := h.dom.exists_eq_add_of_fderiv_eq h.connected.isPreconnected
    (fun x hx => (df x hx).differentiableAt.differentiableWithinAt)
    (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(df x hx).fderiv,(dg x).fderiv]
      exact ContinuousLinearMap.ext (fun w => (h.component vary hx w).trans
        (congrArg (fun z => z * ξ w) (hs x hx))))
  obtain ⟨x,hx⟩ := h.connected.nonempty
  exact ⟨u,v,(hs x hx).symm.trans_ne (h.nonzero vary hx), hs, fun _ hy => hv hy⟩

#print axioms Scaled.volume
#print axioms Scaled.slopeConst
#print axioms Scaled.affine
end PC3461.Global
end
