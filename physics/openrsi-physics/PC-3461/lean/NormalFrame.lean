import NormalGauss

/- Normalize the metric at the center by an explicit orthogonalization.
The input chart need not have orthonormal coordinate vectors. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action

def normalize (m : MetricForm) (u : T) := (Real.sqrt (m u u))⁻¹ • u

theorem frame {m : MetricForm} (sym : ∀ u v, m u v=m v u)
    (pos : ∀ v, v≠0 → 0 < m v v) :
    ∃ L : T ≃L[ℝ] T, ∀ v w, m (L v) (L w)=dot v w := by
  have unit (u : T) (hu : u≠0) : m (normalize m u) (normalize m u)=1 := by
    rw [normalize,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
      Real.sq_sqrt (pos u hu).le,inv_mul_cancel₀ (pos u hu).ne']
  let u := normalize m (1,0)
  have hu : m u u=1 := unit _ (by simp)
  have ux : u.2=0 := by simp [u,normalize]
  let y : T := (0,1)
  let p := y-m u y • u
  have py : p.2=1 := by simp [p,y,ux]
  have pn : p≠0 := by intro e; simp [e] at py
  let v := normalize m p
  have hv : m v v=1 := unit _ pn
  have vx : v.2.im=0 := by simp [v,normalize,py]
  have uv : m u v=0 := by simp [v,normalize,p,hu]
  have vu : m v u=0 := (sym _ _).trans uv
  let z : T := (0,Complex.I)
  let q := z-m u z • u-m v z • v
  have qz : q.2.im=1 := by simp [q,z,ux,vx]
  have qn : q≠0 := by intro e; simp [e] at qz
  let w := normalize m q
  have hw : m w w=1 := unit _ qn
  have uw : m u w=0 := by simp [w,normalize,q,hu,uv]
  have wu : m w u=0 := (sym _ _).trans uw
  have vw : m v w=0 := by simp [w,normalize,q,hv,vu]
  have wv : m w v=0 := (sym _ _).trans vw
  let A : T →ₗ[ℝ] T :=
    { toFun := fun x => x.1 • u+x.2.re • v+x.2.im • w
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_smul] }
  have k (x y : T) : m (A x) (A y)=dot x y := by
    change m (x.1 • u+x.2.re • v+x.2.im • w) (y.1 • u+y.2.re • v+y.2.im • w)=_
    simp [dot,map_add,map_smul,hu,hv,hw,uv,vu,uw,wu,vw,wv]
    ring
  have i : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra e
    have n := dot_pos e
    rw [← k,hx,map_zero] at n
    exact lt_irrefl _ n
  let j := LinearEquiv.ofBijective A ⟨i,LinearMap.surjective_of_injective i⟩
  exact ⟨j.toContinuousLinearEquiv,k⟩

#print axioms frame
end PC3461.Geodesic
end
