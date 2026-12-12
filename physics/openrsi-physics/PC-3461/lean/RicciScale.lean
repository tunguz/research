import RicciResult
import NormPull

/- Constant scaling. Restoring the requested Einstein constant also
recovers the metric in the original unnormalized Killing basis. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global BiaxialHorizon

def scaled (t : ℝ) (a : Chart) : Chart :=
  ⟨fun y => t • a.g y, fun y => t*a.G y, a.c⟩

def EinsteinAt (Λ : ℝ) (a : Chart) (x : E) :=
  (∃ p q, Dual (a.g x) p q) ∧ ∀ p q, Dual (a.g x) p q →
    ∀ y z, contraction a x p q y z = Λ*a.g x y z

variable {a : Chart} {x : E} {t : ℝ}

theorem val (t : ℝ) (a : Chart) (x u w : E) :
    (scaled t a).g x u w = t*a.g x u w := rfl

theorem scale_d (t : ℝ) (a : Chart) (x d u w : E) :
    dg (scaled t a) x d u w = t*dg a x d u w := by
  simp only [dg,val,deriv_const_mul_field]

theorem scale_dd (t : ℝ) (a : Chart) (x l d u w : E) :
    ddg (scaled t a) x l d u w = t*ddg a x l d u w := by
  simp only [ddg,scale_d,deriv_const_mul_field]

theorem Nonsingular.scale (n : Nonsingular a x) (ht : t ≠ 0) :
    Nonsingular (scaled t a) x := by
  apply nonsingular
  intro u hu
  apply n.ext
  intro z
  rw [map_zero,LinearMap.zero_apply]
  exact (mul_eq_zero.mp (hu z)).resolve_left ht

theorem smooth_scale (sa : Smooth a x) (t : ℝ) : Smooth (scaled t a) x :=
  smooth_of_components fun u w => (contDiffAt_const.mul
    (((ContDiffAt.clm_apply sa (contDiffAt_const (c:=u))).clm_apply (contDiffAt_const (c:=w)))))

theorem scale_connection (n : Nonsingular a x) (sa : Smooth a x) (ht : t ≠ 0)
    (u w : E) : conn (scaled t a) x u w = conn a x u w := by
  apply n.ext
  intro z
  have e := (formula (smooth_scale sa t) (n.scale ht)).koszul u w z
  rw [val,scale_d,scale_d,scale_d] at e
  apply mul_left_cancel₀ ht
  linear_combination e/2-t*(formula sa n).koszul u w z/2

theorem scale_R (n : Nonsingular a x) (sa : Smooth a x) (ht : t ≠ 0)
    (u w l d : E) : R (scaled t a) x u w l d = t*R a x u w l d := by
  rw [(formula (smooth_scale sa t) (n.scale ht)).curvature,(formula sa n).curvature]
  simp only [scale_dd,scale_connection n sa ht,val]
  ring

theorem rescale (n : Nonsingular a x) (sa : Smooth a x) (e : Einstein a x)
    {Λ : ℝ} (hl : Λ < 0) : EinsteinAt Λ (scaled (-Λ)⁻¹ a) x := by
  have ht := (inv_pos.mpr (neg_pos.mpr hl)).ne'
  refine ⟨⟨_,_,(n.scale ht).dual⟩,?_⟩
  intro p q ds y z
  let q' := fun i => (-Λ)⁻¹ • q i
  have d : Dual (a.g x) p q' := by
    intro u
    simpa only [q',map_smul,LinearMap.smul_apply,smul_eq_mul,val] using ds u
  have f := e.2 p q' d y z
  simp only [contraction,scale_R n sa ht,val]
  simp only [contraction,q',map_smul,LinearMap.smul_apply,smul_eq_mul] at f
  rw [f]
  field_simp [hl.ne]

theorem unnormalized {Λ l h : ℝ} {d : OrbitData} (p : Norm.Frame Λ l h d)
    (hx : ξ x ∈ Ioo l h) (u w : E) :
    (scaled (-Λ)⁻¹ p.space.chart).g (p.change x) (D p.change x u) (D p.change x w) =
      Norm.metric d p.c x u w := by
  rw [val,p.pullback hx]
  exact inv_mul_cancel_left₀ (neg_ne_zero.mpr p.neg.ne) _

#print axioms scale_connection
#print axioms scale_R
#print axioms rescale
#print axioms unnormalized
end PC3461.Ricci
end
