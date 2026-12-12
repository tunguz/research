import GaussianForm

/- The null radius is a smooth coordinate, and ∂ᵥ generates actual
isometries of the completed spacetime for every cyclic quotient. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Gaussian
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
open Global Atlas Ricci
variable {a : Space} {s : ℝ} {x : E} (d : Filling a s)

def undo (d : Pair.Field) (x : E) : E :=
  (v x,r x * Pair.warp d (Cone.tail x),Cone.tail x)

theorem diffeomorphism (ha : Twisted a) (hs : s^2 = 1) (hx : x ∈ dom) :
    change d.field x ∈ dom ∧ undo d.field x ∈ dom ∧
    undo d.field (change d.field x) = x ∧ change d.field (undo d.field x) = x ∧
    ContDiffAt ℝ ∞ (change d.field) x ∧ ContDiffAt ℝ ∞ (undo d.field) x := by
  have pg := Pair.warp_pos d hs (x:=Cone.tail x) hx
  have dw : ContDiffAt ℝ ∞ (fun y => Pair.warp d.field (Cone.tail y)) x :=
    (Pair.warp_smooth d ha hs (x:=Cone.tail x) hx).comp x Cone.tail.contDiff.contDiffAt
  refine ⟨hx,hx,?_,?_,v.contDiff.contDiffAt.prodMk
    ((r.contDiff.contDiffAt.div dw pg.ne').prodMk Cone.tail.contDiff.contDiffAt),
    v.contDiff.contDiffAt.prodMk ((r.contDiff.contDiffAt.mul dw).prodMk Cone.tail.contDiff.contDiffAt)⟩
  · change (v x,r x / Pair.warp d.field (Cone.tail x)*Pair.warp d.field (Cone.tail x),Cone.tail x) = x
    rw [div_mul_cancel₀ _ pg.ne']
    rfl
  change (v x,r x * Pair.warp d.field (Cone.tail x)/Pair.warp d.field (Cone.tail x),Cone.tail x) = x
  rw [mul_div_cancel_right₀ _ pg.ne']
  rfl

def time (b : ℝ) (x : E) := x + b • T

theorem time_eq (b : ℝ) (x : E) :
    time b x = (v x+b,r x,Cone.tail x) := by
  ext <;> simp [time,T,v,r,Cone.tail]

theorem invariant (b : ℝ) (x u : E) : d.field (time b x) u = d.field x u := by
  rw [time_eq]
  rfl

variable {m : ℕ} [NeZero m] (q : (ZMod m)ˣ)

def flow (b : ℝ) : Spacetime q ≃ₜ Spacetime q :=
  (Homeomorph.addRight b).prodCongr (Homeomorph.refl _)

theorem flow_chart (b s ψ : ℝ) (x : E) :
    project q s ψ (time b x) = flow q b (project q s ψ x) := by
  rw [time_eq]
  rfl

theorem killing (fa : Full a) (ha : Twisted a) (b : ℝ) :
    Atlas.Preserves a a q q (flow q b) := by
  intro s ψ t χ hs ht A B y hy f cf hf rep
  let g := fun z => time (-b) (f z)
  have cg : ContinuousAt g y := cf.add continuousAt_const
  have hg : g y ∈ dom := by rw [show g y = _ from time_eq (-b) (f y)]; exact hf
  have e : Represents q q (Homeomorph.refl _) s ψ t χ g y := by
    filter_upwards [rep] with z hz
    rw [show g z = time (-b) (f z) from rfl,flow_chart,hz]
    change (v z+b+ -b,r z,orbit q (sphere s ψ z)) = (v z,r z,orbit q (sphere s ψ z))
    simp
  obtain ⟨ds,met⟩ := consistent fa ha q _ _ _ _ hs ht A B _ hy g cg hg e
  have fe : f = fun z => g z - (-b) • T := funext fun _ => (add_sub_cancel_right _ _).symm
  have df : D f y = D g y := by
    unfold D
    rw [fe]
    exact ((ds.differentiableAt (by simp)).hasFDerivAt.sub_const _).fderiv
  refine ⟨by rw [fe]; exact ds.sub contDiffAt_const,?_⟩
  intro u
  rw [met,df]
  exact invariant B (-b) _ _

#print axioms diffeomorphism
#print axioms flow_chart
#print axioms killing
end PC3461.Gaussian
end
