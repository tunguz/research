import AdSGeometryFrame

/- Differentiating the two horizontal lift identities and subtracting
cancels all second derivatives and recovers the bracket [L,M]=e.
The same mixed derivative symmetry makes the base differential
constant in vertical directions. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSGeometry

variable {a b : Chart} {s : Set E} {f : E → E} {x : E}

def ray (x u : E) (t : ℝ) := x+t • u
@[simp] theorem ray_zero (x u : E) : ray x u 0 = x := by simp [ray]
theorem ray_d (x u : E) : HasDerivAt (ray x u) u 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)

theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hg : DifferentiableAt ℝ G x) (u : E) :
    HasDerivAt (fun t => G (ray x u t)) (fderiv ℝ G x u) 0 :=
  hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_d x u) (ray_zero x u).symm

theorem proj {F : ℝ → E} {y : E} (p : E →L[ℝ] ℝ) (hd : HasDerivAt F y 0) :
    HasDerivAt (fun t => p (F t)) (p y) 0 :=
  p.hasFDerivAt.comp_hasDerivAt 0 hd

theorem ray_mem (h : IsOpen s) (hx : x ∈ s) (u : E) : ∀ᶠ t in 𝓝 0, ray x u t ∈ s :=
  (ray_d x u).continuousAt.eventually (h.eventually_mem (by simpa using hx : ray x u 0 ∈ s))

private theorem lift_d {F : ℝ → E} {y : E} (hd : HasDerivAt F y 0) :
    HasDerivAt (fun t => L (F t)) (-(r y • e)) 0 :=
  ((proj r hd).smul_const e).const_sub T

private theorem hor_d {F U : ℝ → E} {y z : E} (hf : HasDerivAt F y 0)
    (hu : HasDerivAt U z 0) : HasDerivAt (fun t => hor (F t) (U t))
      (hor (F 0) z - (v (U 0)*r y) • e) 0 := by
  refine (((proj v hu).smul (lift_d hf)).add ((proj r hu).smul_const M)).congr_deriv ?_
  unfold hor
  module

theorem Isometry.df (h : Isometry a b s f) (hx : x ∈ s) :
    DifferentiableAt ℝ f x := (h.smooth x hx).differentiableAt (by norm_num)

private theorem mixed (h : LeafIso a b s f) (hx : x ∈ s)
    {u w : E} {W : E → E} (hw : HasDerivAt (fun t => W (ray x u t)) w 0)
    (orth : ∀ y ∈ s, ∀ z ∈ V, a.g y (W y) z = 0) :
    let J := D₂ f x u (W x) + D f x w
    J = hor (f x) J - (v (D f x (W x))*r (D f x u)) • e := by
  have hdf := (along (h.d2 hx) u).clm_apply hw
  have hd := hor_d (along (h.df hx) u) hdf
  have he : (fun t => D f (ray x u t) (W (ray x u t))) =ᶠ[𝓝 0]
      (fun t => hor (f (ray x u t)) (D f (ray x u t) (W (ray x u t)))) := by
    filter_upwards [ray_mem h.dom hx u] with t ht
    exact h.horizontal ht _ (orth _ ht)
  simpa only [ray_zero] using hdf.unique (hd.congr_of_eventuallyEq he)

def jac (f : E → E) (x : E) :=
  v (D f x T)*r (D f x M) - v (D f x M)*r (D f x T)

theorem jac_hor (h : LeafIso a b s f) (hx : x ∈ s) :
    jac f x = v (D f x (L x))*r (D f x M) - v (D f x M)*r (D f x (L x)) := by
  obtain ⟨hv,hr⟩ := memV.mp (h.vert x hx e eV)
  simp [jac,L,hv,hr]

private theorem cancel {X Y Z : E} {p q : ℝ}
    (ha : X-Z = Y-p • e) (hb : X = Y-q • e) : Z = (p-q) • e := by
  rw [← sub_sub_cancel X Z, ha, hb]
  module

/-- The actual differential carries the connection curvature vector
to the target vector multiplied by the signed base Jacobian. -/
theorem LeafIso.bracket (h : LeafIso a b s f) (hx : x ∈ s) :
    D f x e = jac f x • e := by
  have ha := mixed h hx (u := M) (W := L) (lift_d (ray_d x M)) (fun y hy => (h.src y hy).l)
  have hb := mixed h hx (u := L x) (W := fun _ => M) (hasDerivAt_const (0:ℝ) M)
    (fun y hy => (h.src y hy).m)
  simp only [rM, one_smul, map_neg, ← sub_eq_add_neg, h.symm hx M (L x)] at ha
  simp only [map_zero, add_zero] at hb
  obtain ⟨hv,hr⟩ := memV.mp (h.vert x hx e eV)
  have eh (z : E) : hor (f x) (z - D f x e) = hor (f x) z := by
    simp [hor,hv,hr]
  rw [eh] at ha
  rw [jac_hor h hx]
  exact cancel ha hb

private theorem base_zero (h : LeafIso a b s f) (hx : x ∈ s) {u : E} (hu : u ∈ V)
    (w : E) (p : E →L[ℝ] ℝ) (hp : ∀ z ∈ V, p z = 0) :
    HasDerivAt (fun t => p (D f (ray x u t) w)) 0 0 := by
  have hd (z y : E) : HasDerivAt (fun t => p (D f (ray x z t) y)) (p (D₂ f x z y)) 0 := by
    simpa only [map_zero, add_zero] using proj p
      ((along (h.d2 hx) z).clm_apply (hasDerivAt_const (0:ℝ) y))
  have he : HasDerivAt (fun t => p (D f (ray x w t) u)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [ray_mem h.dom hx w] with t ht
    exact hp _ (h.vert _ ht _ hu)
  exact (hd u w).congr_deriv (by rw [h.symm hx u w]; exact (hd w u).unique he)

theorem LeafIso.jac_deriv (h : LeafIso a b s f) (hx : x ∈ s) {u : E} (hu : u ∈ V) :
    HasDerivAt (fun t => jac f (ray x u t)) 0 0 := by
  have dv (w : E) := base_zero h hx hu w v (fun _ hz => (memV.mp hz).1)
  have dr (w : E) := base_zero h hx hu w r (fun _ hz => (memV.mp hz).2)
  refine (((dv T).fun_mul (dr M)).fun_sub ((dv M).fun_mul (dr T))).congr_deriv ?_
  ring

#print axioms LeafIso.bracket
#print axioms LeafIso.jac_deriv
end PC3461.AdSGeometry
end
