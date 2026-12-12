import IntrinsicReduce

/- Local coordinates of the proper-distance section swept out by the full torus. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Polar Section Walk
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {d : Line.Model H} {k : Track a d}
    {p q : H} {b s t z : ℝ} {w r : Torus} {n v : T} {x : Domain}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

def parameter (t z b : ℝ) (x : Domain) : Domain := (x.1,z+(x.2-t)*b)
def linear (b : ℝ) : Domain →L[ℝ] Domain :=
  (ContinuousLinearMap.id ℝ Plane).prodMap (b • ContinuousLinearMap.id ℝ ℝ)

theorem d_param (t z b : ℝ) (x : Domain) :
    HasFDerivAt (parameter t z b) (linear b) x := by
  have eq : parameter t z b = fun y => linear b y + ((0:Plane),z-t*b) := by
    funext y
    refine Prod.ext (show y.1=y.1+0 from (add_zero _).symm) ?_
    change z+(y.2-t)*b=b*y.2+(z-t*b)
    ring
  rw [eq]
  exact (linear b).hasFDerivAt.add_const _

theorem lin_bij (h : b^2=1) : Function.Bijective (linear b) := by
  have left : Function.LeftInverse (linear b) (linear b) := by
    intro z
    refine Prod.ext rfl ?_
    change b*(b*z.2)=z.2
    rw [← mul_assoc,← sq,h,one_mul]
  exact ⟨left.injective,left.surjective⟩

def localMap (a : Data H) (p q : H) (n : T) (w : Torus) (t z b : ℝ) :=
  sweep a p q n w ∘ parameter t z b

theorem projection (e : Rel a p q ((parameter t z b x).2 • n) v
    (w+LensLattice.reduce x.1)) :
    localMap a p q n w t z b x = v := e.at_point

theorem smooth (e : Rel a p q ((parameter t z b x).2 • n) v (w+LensLattice.reduce x.1)) :
    ContDiffAt ℝ ∞ (localMap a p q n w t z b) x :=
  (smooth_sweep (x:=parameter t z b x) e).comp x (by unfold parameter; fun_prop)

theorem derivative (e : Rel a p q ((parameter t z b x).2 • n) v (w+LensLattice.reduce x.1)) :
    fderiv ℝ (localMap a p q n w t z b) x =
      (fderiv ℝ (sweep a p q n w) (parameter t z b x)).comp (linear b) :=
  ((smooth_sweep (x:=parameter t z b x) e).differentiableAt
    (by simp)).hasFDerivAt.comp x (d_param t z b x) |>.fderiv

theorem velocity (e : Rel a p q ((parameter t z b x).2 • n) v (w+LensLattice.reduce x.1))
    (l : Domain) :
    fderiv ℝ (localMap a p q n w t z b) x l =
      V (a.coord q) v l.1 + D a p q (w+LensLattice.reduce x.1) ((parameter t z b x).2 • n)
        ((b*l.2) • n) := by
  rw [derivative e,ContinuousLinearMap.comp_apply,Field.derivative (x:=parameter t z b x) e]
  rfl

theorem angular (e : Rel a p q ((parameter t z b x).2 • n) v (w+LensLattice.reduce x.1))
    (i : Fin 2) : fderiv ℝ (localMap a p q n w t z b) x (basis (some i)) =
      generator (a.coord q) v i := by simp [velocity e,basis,Field.generator]

theorem radial (e : Rel a p q ((parameter t z b x).2 • n) v (w+LensLattice.reduce x.1)) :
    fderiv ℝ (localMap a p q n w t z b) x (basis none) =
      D a p q (w+LensLattice.reduce x.1) ((parameter t z b x).2 • n) (b • n) := by
  simp [velocity e,basis]

theorem bijective [T2Space H] [ContinuousVAdd Torus H]
    (e : Rel a p q ((parameter t z b x).2 • n) v (w+LensLattice.reduce x.1))
    (u : Horizontal a p ((parameter t z b x).2 • n) n) (h : b^2=1) :
    Function.Bijective (fderiv ℝ (localMap a p q n w t z b) x) := by
  rw [derivative e]
  exact (Field.onto (x:=parameter t z b x) u e).comp (lin_bij h)

#print axioms d_param
#print axioms lin_bij
#print axioms projection
#print axioms smooth
#print axioms derivative
#print axioms velocity
#print axioms angular
#print axioms radial
#print axioms bijective
end PC3461.Intrinsic
end
