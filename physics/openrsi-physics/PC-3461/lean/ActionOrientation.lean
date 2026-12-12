import ActionRotation

/- Orthogonal isotropy can reverse orientation only by an involution
when it fixes a nonzero tangent. All calculations are in real
orthonormal coordinates, without an orientation on the manifold. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace PC3461.Action

def parity (A : Endo) := dot (cross (A (1,0)) (A (0,1))) (A (0,Complex.I))
def Orthogonal (A : Endo) := ∀ x y, dot (A x) (A y)=dot x y

theorem volume_scale (A : Endo) (x y z : T) :
    dot (cross (A x) (A y)) (A z) = parity A * dot (cross x y) z := by
  have e (w : T) : A w = w.1 • A (1,0) + w.2.re • A (0,1) + w.2.im • A (0,Complex.I) := by
    rw [← map_smul,← map_smul,← map_smul,← map_add,← map_add]
    apply congrArg A
    apply Prod.ext
    · simp
    apply Complex.ext <;> simp
  rw [e x,e y,e z]
  simp [dot,cross,parity]
  ring

namespace Orthogonal
variable {A : Endo} (h : Orthogonal A)
include h

theorem injective : Function.Injective A := by
  intro x y e
  apply sub_eq_zero.mp
  by_contra ne
  have d := dot_pos ne
  rw [← h,map_sub,e,sub_self] at d
  simp [dot] at d

theorem cross_image (u v : T) :
    cross (A u) (A v) = parity A • A (cross u v) := by
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective (f:=A.toLinearMap) h.injective
    (cross (A u) (A v)-parity A • A (cross u v))
  have e (x y w : T) : dot (x-y) w = dot x w-dot y w := by simp [dot]; ring
  have d := dot_pos ne
  change A z = _ at hz
  have m : 0 < dot (cross (A u) (A v)-parity A • A (cross u v)) (A z) := by rwa [hz]
  rw [e,dot_smul',h,volume_scale,sub_self] at m
  exact lt_irrefl _ m

theorem square : parity A ^ 2 = 1 := by
  let u : T := (1,0)
  let v : T := (0,1)
  have e := cross_norm (A u) (A v)
  rw [h.cross_image,dot_smul',dot_smul,h,h,h,h,cross_norm] at e
  simpa [u,v,dot,sq] using e

theorem special (e : parity A = 1) : Special A := by
  refine ⟨h,?_⟩
  intro x y z
  rw [volume_scale,e,one_mul]

theorem neg (n : ¬ Special A) : parity A = -1 :=
  (sq_eq_one_iff.mp h.square).resolve_left (fun e => n (h.special e))

theorem reflected (a : Frame) (n : ¬ Special A) (e : A a.e=a.e) (x : T) : A (A x)=x := by
  obtain ⟨y,hy⟩ := a.bijective.surjective (A a.f)
  have i := a.axis y
  rw [hy,← e,h,a.ef] at i
  have f : A a.f=y.2.re • a.f+y.2.im • a.g := by
    rw [← hy,a.combine_eq,← i,zero_smul,zero_add]
  have g : A a.g=y.2.im • a.f-y.2.re • a.g := by
    have u := h.cross_image a.e a.f
    have v : cross a.e a.g = -a.f := by
      rw [Frame.g,cross_cross,a.ef,a.ee,zero_smul,one_smul,zero_sub]
    rw [h.neg n,neg_one_smul,e,f,cross_add,cross_smul,cross_smul,v] at u
    change y.2.re • a.g + y.2.im • -a.f = -A a.g at u
    rw [← neg_eq_iff_eq_neg.mpr u]
    module
  have m := a.norm y
  rw [hy,h,a.ff,dot_sq,← i] at m
  have q : y.2.re^2+y.2.im^2=1 := by linarith
  have ff : A (A a.f)=a.f := by
    rw [f,map_add,map_smul,map_smul,f,g]
    calc
      _ = (y.2.re^2+y.2.im^2) • a.f := by module
      _ = _ := by rw [q,one_smul]
  have gg : A (A a.g)=a.g := by
    rw [g,map_sub,map_smul,map_smul,f,g]
    calc
      _ = (y.2.re^2+y.2.im^2) • a.g := by module
      _ = _ := by rw [q,one_smul]
  obtain ⟨z,rfl⟩ := a.bijective.surjective x
  simp only [a.combine_eq,map_add,map_smul,e,ff,gg]

#print axioms volume_scale
#print axioms square
#print axioms reflected
end Orthogonal
end PC3461.Action
end
