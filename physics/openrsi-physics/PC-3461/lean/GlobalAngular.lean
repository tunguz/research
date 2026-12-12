import GlobalTwist

/- The interval comparison is realized by the differential of the
given spacetime map. The angular part has a single sign given by
the signed Jacobian on the two-dimensional base. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry AdSTwist
variable {a b : Space} {s : Set E} {f : E → E} {x : E} {j u : ℝ}

def embed (w : Plane) : E := w 0 • e + w 1 • W

theorem embed_v (w : Plane) : embed w ∈ V :=
  V.add_mem (V.smul_mem _ eV) (V.smul_mem _ wV)

theorem Space.first (a : Space) (x : E) {w : E} (hw : w ∈ V) :
    a.chart.g x e w = a.P (X x)*(θ w + a.ω (X x)*η w) := by
  rw [a.metric.vertical x _ eV _ hw]
  simp only [show X e = 0 from rfl,show α e = 1 from rfl,show β e = 0 from rfl,
    zero_mul,zero_div,mul_zero,zero_add,add_zero,mul_one]
  rfl

theorem Scaled.shear (h : Scaled a b s f 1 j) (hx : x ∈ s) :
    θ (D f x W) + b.ω (X (f x))*η (D f x W) = j*a.ω (X x) := by
  have met := h.met x hx e W
  have j2 : j^2 = 1 := by simpa using h.sign
  have hp := (a.model.pp _ (Ioo_subset_Icc_self (h.left _ hx))).ne'
  rw [a.first _ wV, h.bracket hx,h.fixed x hx, map_smul,LinearMap.smul_apply,
    smul_eq_mul,b.first _ (h.vert x hx _ wV),h.normEq _ hx,one_pow,one_mul,
    show θ W = 0 from rfl,show η W = 1 from rfl,mul_one,zero_add] at met
  apply mul_left_cancel₀ hp
  linear_combination -j*met - a.P (X x)*(θ (D f x W) + b.ω (X (f x))*η (D f x W))*j2

private theorem transverse_values (ha : Twisted a) (hb : Twisted b)
    (h : Scaled a b s f 1 j) (vary : Varying a) (kk : a.K = b.K)
    (agree : Agrees a b s f u) (hx : x ∈ s) :
    θ (D f x W) = j*gauge a b u ∧ η (D f x W) = j*u := by
  have eq (y) (hy : y ∈ s) :
      θ (D f y W) + b.ω (u * X y)*η (D f y W) =
        j*(gauge a b u + u*b.ω (u*X y)) := by
    have he := h.shear hy
    rwa [(agree.2.2 vary y hy).1,
      ha.omega hb kk agree.1 agree.2.1 (Ioo_subset_Icc_self (h.left y hy))] at he
  have right := sign_maps agree.1 (h.left x hx)
  have dx : HasDerivAt (fun t => u*X (ray x radial t)) u 0 := by
    have der := (proj ξ (ray_d x radial)).const_mul u
    exact der.congr_deriv (show u*ξ radial = u by rw [show ξ radial = 1 from rfl,mul_one])
  have od := (hb.law _ right).comp_of_eq 0 dx (by simp)
  have dt := radial_mixed h.toRel vary hx θ rfl W
  have de := radial_mixed h.toRel vary hx η rfl W
  have d := (dt.fun_add (od.fun_mul de)).unique
    ((((od.const_mul u).const_add (gauge a b u)).const_mul j).congr_of_eventuallyEq
      ((ray_mem h.dom hx radial).mono (fun _ ht => eq _ ht)))
  have hp := b.model.pp _ (Ioo_subset_Icc_self right)
  have hg := b.model.pg _ (Ioo_subset_Icc_self right)
  have hu := (sq_eq_one_iff.mp agree.1).elim (fun e => e.trans_ne one_ne_zero)
    (fun e => show u ≠ 0 by rw [e]; norm_num)
  have hk := hb.pos
  have nz : Real.sqrt b.K / (b.G (u*X x) * b.P (u*X x)^2) * u ≠ 0 :=
    mul_ne_zero (div_ne_zero (Real.sqrt_pos.mpr hk).ne' (mul_ne_zero hg.ne'
      (pow_ne_zero 2 hp.ne'))) hu
  simp only [zero_add,mul_zero,add_zero,ray_zero] at d
  have hit : η (D f x W) = j*u := by
    apply mul_left_cancel₀ nz
    linear_combination d
  exact ⟨by have e := eq x hx; rw [hit] at e; linarith,hit⟩

theorem angularDifferential (ha : Twisted a) (hb : Twisted b)
    (h : Scaled a b s f 1 j) (vary : Varying a) (kk : a.K = b.K)
    (agree : Agrees a b s f u) (hx : x ∈ s) (w : Plane) :
    D f x (embed w) = j • embed (Angle a b u agree.1 w) := by
  have xw := h.component vary hx W
  rw [show ξ W = 0 from rfl,mul_zero] at xw
  obtain ⟨a0,b0⟩ := memV.mp (h.vert x hx _ wV)
  obtain ⟨ht,he⟩ := transverse_values ha hb h vary kk agree hx
  have ew : D f x W = (j*gauge a b u) • e + (j*u) • W := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · simpa [e,W] using (show (D f x W).1 = 0 from a0)
    · simpa [e,W] using (show (D f x W).2.1 = 0 from b0)
    · simpa [e,W] using (show (D f x W).2.2.1 = 0 from xw)
    · simpa [e,W] using (show (D f x W).2.2.2.1 = _ from ht)
    · simpa [e,W] using (show (D f x W).2.2.2.2 = _ from he)
  have a1 : Angle a b u agree.1 w 0 = w 0 + gauge a b u*w 1 := rfl
  have a2 : Angle a b u agree.1 w 1 = u*w 1 := rfl
  rw [embed,embed,a1,a2,map_add,map_smul,map_smul,h.bracket hx,h.fixed _ hx,ew]
  module

structure Angular (a b : Space) (s : Set E) (f : E → E) (j u : ℝ) : Prop where
  iso : PatchIso a b s f
  base : j^2 = 1
  agree : Agrees a b s f u
  matchGram : LensAxes.Match a.data b.data (swap u) (Angle a b u agree.1)
  jacobian : ∀ x ∈ s, jac f x = j
  interval : ∀ x ∈ s, slope f x = u
  differential : ∀ x ∈ s, ∀ w, D f x (embed w) = j • embed (Angle a b u agree.1 w)

theorem PatchIso.angular (h : PatchIso a b s f) (ha : Twisted a) (hb : Twisted b)
    (vary : Varying a) : ∃ j u, Angular a b s f j u := by
  obtain ⟨j,js,sc⟩ := h.unitScale (Real.sqrt_pos.mpr ha.pos).ne' ha.law
  obtain ⟨_,kk,u,agree⟩ := sc.compare
  exact ⟨j,u,h,js,agree,ha.matching hb kk agree.1 agree.2.1,sc.fixed,
    fun _ hx => (agree.2.2 vary _ hx).2,
    fun _ hx => angularDifferential ha hb sc vary kk agree hx⟩

#print axioms Scaled.shear
#print axioms angularDifferential
#print axioms PatchIso.angular
end PC3461.Global
end
