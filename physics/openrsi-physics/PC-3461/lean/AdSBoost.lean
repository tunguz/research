import AdSTwist

/- Explicit lifted base boosts in the c=1 gauge. The change of
r dv is 2 d(log d) and is canceled by the first angular translation.
All formulas are local near x, where the denominator d equals one. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSBoost
open AdSGeometry AdSTwist

variable {A : Chart} {x y : E} {a : ℝ}

def b (x : E) (a : ℝ) := (a-1)*r x/2
def d (x : E) (a : ℝ) (y : E) := 1 + b x a * (v y-v x)
def lift (x : E) (a : ℝ) (y : E) : E :=
  (v x + a*(v y-v x)/d x a y,
   ((d x a y)^2*r y+2*b x a*d x a y)/a,
   X y, α y-2*Real.log (d x a y), β y)

theorem fixed (x : E) {a : ℝ} (ha : 0 < a) : lift x a x = x := by
  have er : (r x + 2*b x a)/a = r x := by unfold b; field_simp; ring
  simp only [lift,d,sub_self,mul_zero,add_zero,zero_div,one_pow,one_mul,
    mul_one,er,Real.log_one,sub_zero]
  rfl

private theorem smooth_lift (hd : d x a y ≠ 0) :
    ContDiffAt ℝ 3 (lift x a) y := by
  unfold lift
  have dc : ContDiffAt ℝ 3 (d x a) y := by unfold d; fun_prop
  have cx : ContDiffAt ℝ 3 X y := by unfold X; fun_prop
  have ca : ContDiffAt ℝ 3 α y := by unfold α; fun_prop
  have cb : ContDiffAt ℝ 3 β y := by unfold β; fun_prop
  fun_prop (disch := assumption)

theorem smooth (x : E) {a : ℝ} (ha : 0 < a) : ContDiffAt ℝ 3 (lift x a) x := by
  have e : d x a x = a/a := by simp [d,ha.ne']
  exact smooth_lift (e.trans_ne (div_ne_zero ha.ne' ha.ne'))

def image (x : E) (a : ℝ) (y u : E) : E :=
  (a*v u/(d x a y)^2,
   ((d x a y)^2*r u + 2*b x a*(d x a y*r y + b x a)*v u)/a,
   X u, α u-2*b x a/d x a y*v u, β u)

private theorem derivative (hd : d x a y ≠ 0) (u : E) :
    D (lift x a) y u = image x a y u := by
  have hv := (proj v (ray_d y u)).sub_const (v x)
  have dd : HasDerivAt (fun t => d x a (ray y u t)) (b x a*v u) 0 :=
    (hv.const_mul (b x a)).const_add 1
  have dx : HasDerivAt (fun t => X (ray y u t)) (X u) 0 := by
    simpa [ray,X] using! (((hasDerivAt_id' (0:ℝ)).mul_const (X u)).const_add (X y))
  have da : HasDerivAt (fun t => α (ray y u t)) (α u) 0 := by
    simpa [ray,α] using! (((hasDerivAt_id' (0:ℝ)).mul_const (α u)).const_add (α y))
  have db : HasDerivAt (fun t => β (ray y u t)) (β u) 0 := by
    simpa [ray,β] using! (((hasDerivAt_id' (0:ℝ)).mul_const (β u)).const_add (β y))
  have dn : d x a (ray y u 0) ≠ 0 := by rwa [ray_zero]
  have h₁ : HasDerivAt (fun t => v (lift x a (ray y u t))) (a*v u/(d x a y)^2) 0 := by
    refine (((hv.const_mul a).fun_div dd dn).const_add (v x)).congr_deriv ?_
    rw [ray_zero]
    unfold d
    ring
  have h₂ : HasDerivAt (fun t => r (lift x a (ray y u t)))
      (((d x a y)^2*r u + 2*b x a*(d x a y*r y + b x a)*v u)/a) 0 := by
    refine ((((dd.fun_pow 2).fun_mul (proj r (ray_d y u))).fun_add
      (dd.const_mul (2*b x a))).div_const a).congr_deriv ?_
    rw [ray_zero]
    ring
  have h₄ : HasDerivAt (fun t => α (lift x a (ray y u t)))
      (α u-2*b x a/d x a y*v u) 0 := by
    refine (da.fun_sub ((dd.log dn).const_mul 2)).congr_deriv ?_
    rw [ray_zero]
    ring
  exact (along ((smooth_lift hd).differentiableAt (by norm_num)) u).unique
    (h₁.prodMk (h₂.prodMk (dx.prodMk (h₄.prodMk db))))

theorem differential {A : Chart} {x : E} {a : ℝ} (hc : A.c = 1) (ha : 0 < a) :
    D (lift x a) x (ell A x) = a • ell A x ∧
    D (lift x a) x (enn A x) = a⁻¹ • enn A x ∧
    ∀ u ∈ V, D (lift x a) x u = u := by
  have de : d x a x = 1 := by simp [d]
  have hd := de.trans_ne one_ne_zero
  refine ⟨?_,?_,?_⟩
  · rw [derivative hd]
    have ve : v (ell A x) = 1 := by simp [ell]
    have re : r (ell A x) = (r x)^2/2 := by simp [ell, offset,hc]
    unfold image
    rw [ve,re,de]
    ext <;> simp [ell,offset,hc,L,T,e,M,X,α,β,b] <;> field_simp <;> ring
  · unfold enn
    rw [map_smul, derivative hd, smul_comm (a⁻¹) (A.G x)⁻¹]
    congr 1
    unfold image
    rw [vM,rM,de]
    ext <;> simp [X,α,β,M,div_eq_mul_inv]
  · intro u hu
    obtain ⟨uv,ur⟩ := memV.mp hu
    rw [derivative hd]
    unfold image
    rw [uv,ur]
    ext <;> simp [X,α,β]
    · exact uv.symm
    · exact ur.symm

/-- The vertical projection for the angular connection dφ+r dv. -/
def part (y u : E) : E := (0,0,X u,α u+r y*v u,β u)
private theorem partV (y u : E) : part y u ∈ V := ⟨rfl,rfl⟩
private theorem split (y u : E) : u = hor y u + part y u := by
  ext <;> simp [part,hor,L,T,M,e,X,α,β,v,r]
  ring

private theorem connection (ha : 0 < a) (hd : d x a y ≠ 0) (u : E) :
    part (lift x a y) (image x a y u) = part y u := by
  have eq : α (image x a y u) + r (lift x a y)*v (image x a y u) = α u+r y*v u := by
    change α u-2*b x a/d x a y*v u +
      ((d x a y)^2*r y+2*b x a*d x a y)/a * (a*v u/(d x a y)^2) = _
    field_simp
    ring
  rw [part, eq]
  rfl

private theorem metric (hc : A.c=1) (h : Regular A y)
    (sym : ∀ u w, A.g y u w = A.g y w u) (u w : E) :
    A.g y u w =
      A.G y*(v u*r w+r u*v w-(r y)^2*v u*v w)+A.g y (part y u) (part y w) := by
  have hv (z : E) : A.g y (part y z) (L y) = 0 := (sym _ _).trans (h.l _ (partV _ _))
  have hw (z : E) : A.g y (part y z) M = 0 := (sym _ _).trans (h.m _ (partV _ _))
  have eq := congrArg₂ (fun p q => A.g y p q) (split y u) (split y w)
  change A.g y u w = _ at eq
  rw [eq]
  simp only [hor,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    hv,hw,h.l _ (partV _ _),h.m _ (partV _ _),h.ll,h.mm,h.lm,h.ml,hc]
  ring

private theorem base (ha : 0 < a) (hd : d x a y ≠ 0) (u w : E) :
    v (image x a y u)*r (image x a y w) + r (image x a y u)*v (image x a y w) -
      (r (lift x a y))^2*v (image x a y u)*v (image x a y w) =
    v u*r w+r u*v w-(r y)^2*v u*v w := by
  have ev (z : E) : v (image x a y z) = a*v z/(d x a y)^2 := rfl
  have er (z : E) : r (image x a y z) =
      ((d x a y)^2*r z + 2*b x a*(d x a y*r y + b x a)*v z)/a := rfl
  have er' : r (lift x a y) = ((d x a y)^2*r y+2*b x a*d x a y)/a := rfl
  simp only [ev,er,er']
  field_simp
  ring

private theorem pullback (hc : A.c=1) (ha : 0 < a) (hp : Profile A) (hd : d x a y ≠ 0)
    (hy : Regular A y ∧ ∀ u w, A.g y u w = A.g y w u)
    (hz : Regular A (lift x a y) ∧ ∀ u w, A.g (lift x a y) u w = A.g (lift x a y) w u)
    (u w : E) : A.g y u w = A.g (lift x a y) (D (lift x a) y u) (D (lift x a) y w) := by
  obtain ⟨Γ,_,_,_,warp,vert⟩ := hp
  rw [metric hc hy.1 hy.2 u w, metric hc hz.1 hz.2, derivative hd, derivative hd,
    base ha hd, connection ha hd, connection ha hd, warp, warp,
    vert _ _ (partV _ _) _ (partV _ _),vert (lift x a y) _ (partV _ _) _ (partV _ _)]
  rfl

private theorem bij (ha : 0 < a) (hd : d x a y ≠ 0) :
    Function.Bijective (D (lift x a) y) := by
  have ker (u : E) (hu : D (lift x a) y u = 0) : u = 0 := by
    rw [derivative hd] at hu
    have huv : a * v u / d x a y ^ 2 = 0 := congrArg v hu
    have vu := (mul_eq_zero.mp ((div_eq_zero_iff.mp huv).resolve_right (pow_ne_zero _ hd))).resolve_left ha.ne'
    have hur : ((d x a y)^2*r u + 2*b x a*(d x a y*r y + b x a)*v u)/a = 0 :=
      congrArg r hu
    rw [vu,mul_zero,add_zero] at hur
    have ru := (mul_eq_zero.mp ((div_eq_zero_iff.mp hur).resolve_right ha.ne')).resolve_left (pow_ne_zero _ hd)
    have hv : part y u = 0 := by rw [← connection ha hd u,hu]; simp [part,X,α,β]
    exact (split y u).trans (by simp [hor,vu,ru,hv])
  have inj : Function.Injective (D (lift x a) y) := by
    intro u w he
    exact sub_eq_zero.mp (ker (u-w) (by rw [map_sub,he,sub_self]))
  exact ⟨inj,LinearMap.surjective_of_injective (f := (D (lift x a) y).toLinearMap) inj⟩

/-- The same map used for the boost differential is an isometry on
a neighborhood of x. Its denominator is nonzero there by continuity. -/
theorem localIso {A : Chart} {x : E} {a : ℝ} (hc : A.c = 1) (ha : 0 < a)
    (hp : Profile A) (hr : ∀ᶠ y in 𝓝 x, Regular A y ∧ ∀ u w, A.g y u w = A.g y w u) :
    ∃ s ∈ 𝓝 x, AdSGeometry.Isometry A A s (lift x a) := by
  have hd : d x a x ≠ 0 := by simp [d]
  have dc : ContinuousAt (d x a) x := by unfold d; fun_prop
  have hl : Tendsto (lift x a) (𝓝 x) (𝓝 x) := by
    simpa only [fixed x ha] using (smooth_lift hd).continuousAt.tendsto
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp ((dc.eventually_ne hd).and (hr.and (hl.eventually hr)))
  refine ⟨s,ho.mem_nhds hx,ho,?_,?_,?_,?_,?_⟩
  · exact fun _ hy => (hs hy).2.1.1
  · exact fun _ hy => (hs hy).2.2.1
  · exact fun _ hy => (smooth_lift (hs hy).1).of_le (by norm_num)
  · exact fun _ hy => bij ha (hs hy).1
  · exact fun _ hy => pullback hc ha hp (hs hy).1 (hs hy).2.1 (hs hy).2.2

#print axioms smooth
#print axioms fixed
#print axioms differential
#print axioms localIso
end PC3461.AdSBoost
end
