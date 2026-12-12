import CreatedAtlas

/- Lift of the radial homeomorphism to the particular solid-torus
chart at a horizon point. The radial coordinate is rescaled before
applying the Gaussian null transformation. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section
namespace PC3461.Created
open Global Original LensTorus AdSGeometry
variable {n : ℕ} [NeZero n] {Λ : ℝ} {a : Space} {q : (ZMod n)ˣ}
    {p : Horizon q} {x : E}

def before (Λ : ℝ) (p : Horizon q) (x : E) : E :=
  (v x,r x*(-Λ),offset (center p).base (rest x))

theorem smooth_before (Λ : ℝ) (p : Horizon q) : ContDiff ℝ ∞ (before Λ p) :=
  v.contDiff.prodMk ((r.contDiff.mul contDiff_const).prodMk
    ((offset_smooth _).comp rest.contDiff))

theorem before_D (Λ : ℝ) (p : Horizon q) (x u : E) :
    D (before Λ p) x u = (v u,r u*(-Λ),lin (rest u)) := by
  rw [mul_comm (r u)]
  exact DFunLike.congr_fun (v.hasFDerivAt.prodMk ((r.hasFDerivAt.mul_const (-Λ)).prodMk
    ((offset_D (center p).base (rest x)).comp x rest.hasFDerivAt))).fderiv u

def into (Λ : ℝ) (ha : Twisted a) (p : Horizon q) :=
  Gaussian.change (filling ha p).field ∘ before Λ p

variable (hl : Λ<0) (fa : Full a) (ha : Twisted a)
    (hx : x ∈ domain (atlas hl fa ha q) p)

include hx

theorem inside_before : before Λ p x ∈ Atlas.dom := (center p).inside _ hx

theorem smooth_change : ContDiffAt ℝ ∞ (Gaussian.change (filling ha p).field) (before Λ p x) := by
  have h : Cone.tail (before Λ p x) ∈ Pair.solid := inside_before hl fa ha hx
  have w := (Pair.warp_smooth (filling ha p) ha (center p).sign h).comp
    (before Λ p x) Cone.tail.contDiff.contDiffAt
  exact v.contDiff.contDiffAt.prodMk ((r.contDiff.contDiffAt.div w
    (Pair.warp_pos _ (center p).sign h).ne').prodMk Cone.tail.contDiff.contDiffAt)

theorem smooth_into : ContDiffAt ℝ ∞ (into Λ ha p) x :=
  (smooth_change hl fa ha hx).comp x (smooth_before _ _).contDiffAt

theorem represents :
    Original.Lift (input (atlas hl fa ha q) (potential Λ a q) p)
      (disk q (center p).s (center p).ψ (filling ha p)) (homeo hl a q) (into Λ ha p) x := by
  filter_upwards [(opened _ _).eventually_mem hx] with y hy
  let j := center p
  let z := offset j.base (rest y)
  have hz : z ∈ Pair.solid := j.inside _ hy
  have w := (formula (Λ:=Λ) q (filling ha p) ha j.sign j.ψ hz).1
  change (v y,r y*(-Λ)/Pair.warp (filling ha p).field z,Pair.project q j.s j.ψ z)=
    (v y,r y*radius Λ a q (j.chart (rest y)),j.chart (rest y))
  rw [j.rep,w,mul_div_assoc]

theorem pulled (u : E) :
    (filling ha p).field (into Λ ha p x) (D (into Λ ha p) x u) =
      (-Λ)*field (atlas hl fa ha q) (potential Λ a q) p x u := by
  let j := center p
  let z := offset j.base (rest x)
  let A := filling ha p
  have hz : z ∈ Pair.solid := j.inside _ hx
  have w := (formula (Λ:=Λ) q A ha j.sign j.ψ hz).2
  rw [into,D,fderiv_comp x ((smooth_change hl fa ha hx).differentiableAt (by simp))
    ((smooth_before Λ p).contDiffAt.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    Function.comp_apply,Gaussian.normal_form A ha j.sign (inside_before hl fa ha hx),
    show fderiv ℝ (before Λ p) x u=(v u,r u*(-Λ),lin (rest u)) from before_D Λ p x u]
  change 2*v u*(r u*(-Λ))+Pair.metric A.field z (lin (rest u)) +
      2*(r x*(-Λ))*v u*Pair.form A.field z (lin (rest u)) +
      (r x*(-Λ))^2*v u^2*Gaussian.F A.field z =
    (-Λ)*(2*v u*r u + G Λ A.field z (rest u) (rest u) +
      2*r x*v u*B A.field z (rest u) + r x^2*v u^2*potential Λ a q (j.chart (rest x)))
  rw [j.rep,w,diagonal A fa ha j.sign Λ hz,covector A fa ha j.sign hz]
  have ne := hl.ne
  field_simp
  ring

#print axioms represents
#print axioms pulled
end PC3461.Created
end
