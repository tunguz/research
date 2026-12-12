import HopfAxes

/- The vertical metric recovers the round metric and the signed Hopf
contact form. This does not impose any torus-equivariance condition. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Hopf
open Global AdSGeometry
variable {a b : Space} {m : ℝ} {x w : E} {s : Set E} {f : E → E} {j : ℝ}

private theorem algebra {m x : ℝ} (pp : 0 < P m) (pb : 0 < B m)
    (px : 0 < 1-x^2) (p u c : ℝ) :
    p*p/(B m*(1-x^2)/m) + P m*(2*scale m*rate m*c)*(2*scale m*rate m*c) +
      (B m*(1-x^2)/m)/P m * (scale m*u)*(scale m*u) =
    4*m/B m*(p^2/(4*(1-x^2))+(1-x^2)/4*u^2+c^2-c^2) +
      P m*(2*scale m*rate m*c)^2 := by
  have eq : scale m ^ 2 = m^2*P m/B m^2 := by
    rw [scale,div_pow,mul_pow,Real.sq_sqrt pp.le]
  rw [add_sub_cancel_right, mul_assoc (P m),← sq, mul_assoc (_/P m), ← sq (scale m*u),mul_pow (scale m) u,eq]
  field_simp
  ring

theorem metric (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q)
    (hx : x ∈ band) (hw : w ∈ V) :
    a.chart.g x w w =
      4*m/B m*(normSq (Dz a x w) - contact (z a x) (Dz a x w)^2) +
      P m*(2*scale m*rate m*contact (z a x) (Dz a x w))^2 := by
  have hi : X x ∈ J := hx
  have pd : 0 < 1-X x^2 := by nlinarith [hi.1,hi.2]
  obtain ⟨_,pp,pb,_⟩ := positive ha ma
  obtain ⟨eg,ep,eq⟩ := ma.2 _ (Ioo_subset_Icc_self hi)
  obtain ⟨ec,ee⟩ := hopf_angles ha ma hx w
  rw [a.metric.vertical _ _ hw _ hw,eg,ep,eq,show α w = θ w from rfl,show β w = η w from rfl,
    ec,ee,length a hx]
  exact algebra pp pb pd (X w) _ _

theorem generator (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q)
    (hx : x ∈ band) (hw : w ∈ V) :
    a.chart.g x e w = P m*(2*scale m*rate m*contact (z a x) (Dz a x w)) := by
  have hi : X x ∈ J := hx
  rw [a.first _ hw,(hopf_angles ha ma hx w).1,(ma.2 _ (Ioo_subset_Icc_self hi)).2.1]
  rfl

theorem injective (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q)
    (hx : x ∈ band) : Set.InjOn (Dz a x) V := by
  intro u hu w hw e
  have tv := V.sub_mem hu hw
  have eq := metric ha ma hx tv
  rw [map_sub (Dz a x),e,sub_self] at eq
  conv_rhs at eq => simp [contact,herm,normSq]
  have em : a.chart.g x (u-w) (u-w) = (metricChart a.G a.P a.Q a.ω).g x (u-w) (u-w) :=
    (a.metric.vertical x _ tv _ tv).trans ((modelSpace a.model a.ω).metric.vertical x _ tv _ tv).symm
  by_contra hn
  exact ((model_reg a.model a.ω hx).vp _ tv (sub_ne_zero.mpr hn)).ne' (em.symm.trans eq)

theorem transport (ha : Twisted a) (hb : Twisted b)
    (ma : Homogeneous a.K m a.G a.P a.Q) (mb : Homogeneous b.K m b.G b.P b.Q)
    (h : Scaled a b s f 1 j) (hx : x ∈ s) (hw : w ∈ V) :
    normSq (Dz b (f x) (D f x w)) = normSq (Dz a x w) ∧
    contact (z b (f x)) (Dz b (f x) (D f x w)) = j*contact (z a x) (Dz a x w) := by
  obtain ⟨pm,pp,pb,pr,ps⟩ := positive ha ma
  have src : x ∈ band := h.left _ hx
  have tgt : f x ∈ band := h.right _ hx
  have hv := h.vert x hx w hw
  have sgn : j^2 = 1 := by simpa using h.sign
  have g := h.met x hx e w
  rw [h.bracket hx,h.fixed x hx,map_smul,LinearMap.smul_apply,smul_eq_mul,
    generator ha ma src hw,generator hb mb tgt hv] at g
  have ct : contact (z b (f x)) (Dz b (f x) (D f x w)) = j*contact (z a x) (Dz a x w) := by
    apply mul_left_cancel₀ (show P m*(2*scale m*rate m) ≠ 0 from by positivity)
    linear_combination -j*g -
      (P m*(2*scale m*rate m)*contact (z b (f x)) (Dz b (f x) (D f x w)))*sgn
  refine ⟨?_,ct⟩
  have met := h.met x hx w w
  rw [metric ha ma src hw,metric hb mb tgt hv,ct,mul_pow j,sgn,one_mul,
    mul_left_comm _ j,mul_pow j,sgn,one_mul] at met
  apply mul_left_cancel₀ (show 4*m/B m ≠ 0 from by positivity)
  linear_combination -met

#print axioms metric
#print axioms generator
#print axioms injective
#print axioms transport
end PC3461.Hopf
end
