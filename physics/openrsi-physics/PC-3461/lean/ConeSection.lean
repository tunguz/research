import ConeInverse
import HopfMetric

/- Turn a regular section into an open subset of the Euclidean cone.
In particular the radial variable is an auxiliary radius, unrelated
to the spacetime coordinate r. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Cone
open Hopf Global AdSGeometry

def inc : Tangent →L[ℝ] E :=
  (ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inr ℝ ℝ _)
def tail : E →L[ℝ] Tangent :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
def leaf (x : E) (p : Tangent) : E := (v x,AdSGeometry.r x,p)

theorem leaf_tail (x : E) : leaf x (tail x) = x := rfl
theorem tangent (p : Tangent) : inc p ∈ V := ⟨rfl,rfl⟩
theorem dleaf (x : E) (p : Tangent) : HasFDerivAt (leaf x) inc p := by
  have e : leaf x = fun y => (v x,AdSGeometry.r x,0)+inc y := by
    ext <;> simp [leaf,inc]
  rw [e]
  exact inc.hasFDerivAt.const_add _
theorem smooth_leaf (x : E) : ContDiff ℝ 2 (leaf x) := by unfold leaf; fun_prop

def radial (F : Tangent → C) (y : Domain) : C := y.1 • F y.2
theorem dradial {F : Tangent → C} {y : Domain} (h : DifferentiableAt ℝ F y.2)
    (w : Domain) : fderiv ℝ (radial F) y w =
      y.1 • fderiv ℝ F y.2 w.2 + w.1 • F y.2 := by
  have q := (ContinuousLinearMap.fst ℝ ℝ Tangent).hasFDerivAt (x:=y)
  have r := h.hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ ℝ Tangent).hasFDerivAt
  exact DFunLike.congr_fun (q.smul r).fderiv w

theorem radial_smooth {F : Tangent → C} {y : Domain} (h : ContDiffAt ℝ 2 F y.2) :
    ContDiffAt ℝ 2 (radial F) y :=
  contDiffAt_fst.smul (h.comp y contDiffAt_snd)

theorem norm_sum (a b : ℝ) (p q : C) (hp : normSq p = 1) (hq : dot p q = 0) :
    normSq (a • q + b • p) = a^2*normSq q + b^2 := by
  have e (c : ℝ) (u : C) : normSq (c • u) = c^2*normSq u := by
    simp only [normSq,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [norm_add,e,e,hp,dot_flip,dot_scale,dot_flip,dot_scale,dot_flip,hq]
  ring

theorem contact_sum (a b : ℝ) (p q : C) :
    contact (a • p) (a • q + b • p) = a^2 * contact p q := by
  simp [contact,herm,Complex.real_smul]
  ring

variable {a b : Space} {x : E} {m j : ℝ}

def spherical (a : Space) (x : E) := z a ∘ leaf x

theorem spherical_smooth (a : Space) (x : E) {u : Tangent} (h : leaf x u ∈ band) :
    ContDiffAt ℝ 2 (spherical a x) u :=
  (Hopf.smooth a h).comp u (smooth_leaf x).contDiffAt

theorem dspherical (a : Space) (x : E) {u : Tangent} (h : leaf x u ∈ band) (v : Tangent) :
    fderiv ℝ (spherical a x) u v = Dz a (leaf x u) (inc v) :=
  DFunLike.congr_fun ((((Hopf.smooth a h).differentiableAt (by norm_num)).hasFDerivAt.comp u
    (dleaf x u)).fderiv) v

theorem coordinate (ha : Twisted a) (ma : Homogeneous a.K m a.G a.P a.Q) (hx : x ∈ band) :
    Coordinate (radial (spherical a x)) (1,tail x) := by
  have s := spherical_smooth a x (u := tail x) hx
  refine ⟨radial_smooth s,?_⟩
  suffices h : ∀ w, fderiv ℝ (radial (spherical a x)) (1,tail x) w = 0 → w = 0 by
    exact fun u v e => sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))
  intro w hw
  rw [dradial (y:=(1,tail x)) (s.differentiableAt (by norm_num))] at hw
  have d := dspherical a x (u := tail x) hx w.2
  change fderiv ℝ (spherical a x) (tail x) w.2 = Dz a x (inc w.2) at d
  simp only [one_smul,d] at hw
  have eq : Dz a x (inc w.2) = -(w.1 • z a x) := eq_neg_of_add_eq_zero_left hw
  have r : w.1 = 0 := by
    have o : dot (z a x) (Dz a x (inc w.2)) = 0 := Hopf.orthogonal a hx _
    rw [eq,← neg_smul,dot_flip,dot_scale,dot_self,Hopf.unit] at o
    linarith
  rw [r,zero_smul,neg_zero] at eq
  have c := Hopf.injective ha ma hx (tangent w.2) V.zero_mem (eq.trans (map_zero _).symm)
  exact Prod.ext r (congrArg tail c)

#print axioms norm_sum
#print axioms contact_sum
#print axioms coordinate
end PC3461.Cone
end
