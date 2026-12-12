import PairLaplacian

/- Extension by the identity on the two real coordinates. Every
horizon pair isometry on a common regular patch gives a spacetime
isometry on that patch. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Pair
open Global AdSGeometry

def extend (f : T → T) (x : E) : E := (v x,r x,f (Cone.tail x))
def tilt (x z : E) : T := Cone.tail z+(r x*v z) • j

variable {a b : Space} {f : T → T} {x : E}

theorem ext_smooth (h : ContDiffAt ℝ 3 f (Cone.tail x)) : ContDiffAt ℝ 3 (extend f) x :=
  v.contDiff.contDiffAt.prodMk (r.contDiff.contDiffAt.prodMk (h.comp x Cone.tail.contDiff.contDiffAt))

theorem dext (h : DifferentiableAt ℝ f (Cone.tail x)) (u : E) :
    AdSGeometry.D (extend f) x u = (v u,r u,D f (Cone.tail x) (Cone.tail u)) :=
  DFunLike.congr_fun ((v.hasFDerivAt.prodMk (r.hasFDerivAt.prodMk
    (h.hasFDerivAt.comp x Cone.tail.hasFDerivAt))).fderiv) u

theorem square (fa : Full a) (hx : x ∈ band) (z : E) :
    a.chart.g x z z = a.G (Cone.tail x).1 * (-(r x*v z)^2+2*v z*r z) +
      gram a (Cone.tail x) (tilt x z) (tilt x z) := by
  have e := Disk.square fa hx (v z) (r z) (ξ z) ![θ z,η z]
  change a.chart.g x z z = Disk.warped _ _ _ _ _ _ _ at e
  have t : tilt x z = (ξ z,θ z+r x*v z,η z) := by
    change (ξ z + r x*v z*0,θ z+r x*v z*1,η z+r x*v z*0) = _
    simp
  rw [e,t]
  change _ = a.G (AdSGeometry.X x)*_+gram a (AdSGeometry.X x,θ x,η x) _ _
  simp only [Disk.warped,Disk.rest,Disk.shear,gram,diag,shear,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem Local.metrical (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (h : Local a b f (Cone.tail x)) (u z : E) :
    a.chart.g x u z = b.chart.g (extend f x) (AdSGeometry.D (extend f) x u)
      (AdSGeometry.D (extend f) x z) := by
  have hx : x ∈ band := h.left
  have hf : extend f x ∈ band := h.right
  have s := (h.unit ha hb).1
  have p : b.G (Cone.tail (extend f x)).1 = a.G (Cone.tail x).1 :=
    s.self_of_nhds.trans (one_mul _)
  have j1 : D f (Cone.tail x) j = j := by simpa using (s.gen_eq h).symm
  apply Hom.polarize fa fb hx hf _ u z
  intro y
  have e : D f (Cone.tail x) (tilt x y) =
      tilt (extend f x) (AdSGeometry.D (extend f) x y) := by
    rw [tilt,tilt,map_add,map_smul,j1,dext h.df]
    rfl
  rw [square fa hx,square fb hf,p,h.met,e,dext h.df]
  rfl

variable {m n : ℕ} [NeZero m] [NeZero n] {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

def promote (φ : Horizon q ≃ₜ Horizon w) : Spacetime q ≃ₜ Spacetime w :=
  (Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr φ)
def pi (a : Space) (q : (ZMod m)ˣ) (z : T) : Horizon q := (projection a q (Cone.inc z)).2.2

def Reg (a b : Space) (q : (ZMod m)ˣ) (w : (ZMod n)ˣ) (φ : Horizon q → Horizon w) :=
  ∀ z ∈ dom, φ (pi a q z) ∈ pi b w '' dom →
    ∃ f : T → T, Local a b f z ∧ ∀ᶠ y in 𝓝 z, pi b w (f y) = φ (pi a q y)

theorem Reg.extend_map {φ : Horizon q ≃ₜ Horizon w}
    (fa : Full a) (fb : Full b) (ha : Twisted a) (hb : Twisted b)
    (reg : Reg a b q w φ) :
    Overlap a b (projection a q) (projection b w) (promote φ) := by
  apply Global.Preserves.overlap fa fb ha hb
  intro x hx g cg hg e
  have hit : φ (pi a q (Cone.tail x)) ∈ pi b w '' dom :=
    ⟨Cone.tail (g x),hg,congrArg (fun y => y.2.2) e.self_of_nhds⟩
  obtain ⟨f,h,rep⟩ := reg _ hx hit
  have ec := ext_smooth (x:=x) h.smooth
  have near : ∀ᶠ y in 𝓝 x, projection b w (g y) = projection b w (extend f y) := by
    filter_upwards [e,Cone.tail.continuous.continuousAt.eventually rep] with y ey hy
    exact ey.trans (congrArg (fun z => (v y,r y,z)) hy.symm)
  obtain ⟨l,_,et⟩ := transition hb cg ec.continuousAt hg h.right near
  have ds : ContDiffAt ℝ 3 (fun z => shift (extend f z) l) x := ec.add contDiffAt_const
  have de : AdSGeometry.D g x = AdSGeometry.D (extend f) x := et.fderiv_eq.trans
    (((ec.differentiableAt (by norm_num)).hasFDerivAt).add_const (turn l)).fderiv
  refine ⟨ds.congr_of_eventuallyEq et,?_⟩
  intro u z
  rw [h.metrical fa fb ha hb,et.self_of_nhds,de]
  exact (translation fb h.right l _ _).symm

#print axioms square
#print axioms Local.metrical
#print axioms Reg.extend_map
end PC3461.Pair
end
