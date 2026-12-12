import FieldSweep
import RadialConserve

/- The regular angular chart has nonsingular derivative. Every unit horizontal vector has radial speed ±1 and zero angular speed. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {p q : H} {u v n : T} {t : Torus}
variable {x : Domain} {s z : ℝ} {m : T}

structure Horizontal (a : Data H) (p : H) (u n : T) : Prop where
  inside : u ∈ (a.coord p).source
  unit : a.g p u n n = 1
  perp : ∀ w, a.g p u n (V (a.coord p) u w) = 0
  free : Line.FreeAt (a.coord p u)

def Straight (a : Data H) (p : H) (n : T) (z : ℝ) :=
  ∀ᶠ y in 𝓝 z, Horizontal a p (y • n) n

variable [ContinuousVAdd Torus H] [T2Space H]

omit [T2Space H] in
theorem perpendicular (h : Horizontal a p u n) (e : Rel a p q u v t)
    (w : Plane) : a.g q v (D a p q t u n) (V (a.coord q) v w) = 0 := by
  rw [← e.natural,e.metric,h.perp]

theorem split (h : Horizontal a p u n) (e : Rel a p q u v t)
    {w : Plane} {r : ℝ} (k : V (a.coord q) v w + D a p q t u (r • n) = m)
    (j : ∀ b, a.g q v m (V (a.coord q) v b) = 0) :
    w = 0 ∧ D a p q t u (r • n) = m := by
  have o := j w
  rw [← k,map_smul,map_add,add_apply,map_smul,
    smul_apply,perpendicular h e,smul_zero,add_zero] at o
  have b : V (a.coord q) v w = 0 := by
    by_contra f
    exact (a.positive _ _ e.target _ f).ne' o
  rw [b,zero_add] at k
  refine ⟨?_,k⟩
  apply regular h.inside h.free
  apply e.injective
  rw [e.natural,b,map_zero,map_zero]

theorem onto (h : Horizontal a p (x.2 • n) n)
    (e : Rel a p q (x.2 • n) v (t+LensLattice.reduce x.1)) :
    Function.Bijective (fderiv ℝ (sweep a p q n t) x) := by
  let A := fderiv ℝ (sweep a p q n t) x
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro y hy
    unfold A at hy
    rw [derivative e] at hy
    obtain ⟨w,k⟩ := split h e hy (fun _ => by simp)
    have z := e.injective (k.trans (map_zero _).symm)
    have u : n ≠ 0 := fun hn => by have f := h.unit; simp [hn] at f
    exact Prod.ext w ((smul_eq_zero.mp z).resolve_right u)
  have d : Module.finrank ℝ Domain = Module.finrank ℝ T :=
    by simp [Domain,Plane,T,Module.finrank_prod,Complex.finrank_real_complex]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=A.toLinearMap) d).mp inj⟩

theorem parallel (h : Horizontal a p (x.2 • n) n)
    (e : Rel a p q (x.2 • n) v (t+LensLattice.reduce x.1))
    (g : Horizontal a q v m) {y : Domain} (l : fderiv ℝ (sweep a p q n t) x y = m) :
    y.1 = 0 ∧ y.2^2=1 := by
  rw [derivative e] at l
  obtain ⟨w,k⟩ := split h e l g.perp
  refine ⟨w,?_⟩
  have u := g.unit
  rw [← k,e.metric,map_smul,map_smul,smul_apply,h.unit,
    smul_eq_mul,smul_eq_mul,mul_one] at u
  exact (sq _).trans u

#print axioms perpendicular
#print axioms split
#print axioms onto
#print axioms parallel
end PC3461.Field
end
