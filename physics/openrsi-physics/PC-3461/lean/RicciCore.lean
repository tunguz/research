import PairLocal

/- Coordinate Riemann tensor and its two contractions. No assumption
about the orbit directions enters these definitions. -/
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

abbrev One := E →L[ℝ] ℝ
abbrev Jet₁ := E →L[ℝ] Form
abbrev Jet₂ := E →L[ℝ] Jet₁
local instance i₁ : NormedAddCommGroup One := inferInstance
local instance i₁' : NormedSpace ℝ One := inferInstance
local instance i₂ : NormedAddCommGroup Jet₂ := inferInstance
local instance i₂' : NormedSpace ℝ Jet₂ := inferInstance

def lower (A : Jet₁) (i j : E) : One where
  toFun z := (A i j z + A j i z - A z i j) / 2
  map_add' := by
    intros
    simp only [map_add,add_apply]
    ring
  map_smul' := by
    intros
    simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  cont := by fun_prop

def conn (a : Chart) (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] E := by
  refine LinearMap.mk₂ ℝ
    (fun i j => (coeff a x).inverse (lower (fderiv ℝ (coeff a) x) i j)) ?_ ?_ ?_ ?_
  all_goals
    intros
    first | rw [← map_add] | rw [← map_smul]
    apply congrArg (coeff a x).inverse
    apply ContinuousLinearMap.ext
    intro z
    simp only [lower,ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk,
      map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring

theorem conn_apply (a : Chart) (x i j : E) :
    conn a x i j = (coeff a x).inverse (lower (fderiv ℝ (coeff a) x) i j) := rfl

def component (B : Jet₂) (g : AdSGeometry.Metric) (C : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (l n u w : E) : ℝ :=
  (B u n l w + B w l n u - B w n l u - B u l n w)/2 +
    g (C l w) (C n u) - g (C l u) (C n w)

def tensor (B : Jet₂) (g : AdSGeometry.Metric) (C : E →ₗ[ℝ] E →ₗ[ℝ] E) : Tensor4 E := by
  refine LinearMap.mk₂ ℝ (fun l n => LinearMap.mk₂ ℝ (component B g C l n)
    ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
  all_goals
    intros
    try apply LinearMap.ext; intro u; apply LinearMap.ext; intro w
    simp only [component,LinearMap.mk₂_apply,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,add_apply,smul_apply,smul_eq_mul]
    ring

def R (a : Chart) (x : E) : Tensor4 E :=
  tensor (fderiv ℝ (fderiv ℝ (coeff a)) x) (a.g x) (conn a x)

def Dual (g : AdSGeometry.Metric) (p q : Fin 5 → E) :=
  ∀ z : E, ∑ i, g (q i) z • p i = z

def contraction (a : Chart) (x : E) (p q : Fin 5 → E) (u w : E) :=
  ∑ i, R a x (p i) u (q i) w

/-- Einstein equation at Λ = -1. Existence of a dual pair is part
of the definition and the equality is tested on every dual pair. -/
def Einstein (a : Chart) (x : E) : Prop :=
  (∃ p q, Dual (a.g x) p q) ∧
    ∀ p q, Dual (a.g x) p q → ∀ u w, contraction a x p q u w = -a.g x u w

variable {a : Chart} {x : E}

def Nonsingular (a : Chart) (x : E) : Prop := (coeff a x).IsInvertible

theorem nonsingular (h : ∀ u, (∀ v, a.g x u v = 0) → u = 0) : Nonsingular a x := by
  have inj : Function.Injective (coeff a x).toLinearMap := by
    intro u w e
    apply sub_eq_zero.mp
    apply h
    intro z
    change coeff a x (u-w) z = 0
    have eq : coeff a x u = coeff a x w := e
    rw [map_sub,eq,sub_self,zero_apply]
  have dim : Module.finrank ℝ E = Module.finrank ℝ One := by
    have e : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] One := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,Module.finrank_linearMap_self]
  exact ⟨(LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv,
    rfl⟩

theorem Nonsingular.eq (h : Nonsingular a x) (v : One) :
    coeff a x ((coeff a x).inverse v) = v :=
  (ContinuousLinearMap.IsInvertible.inverse_apply_eq h |>.mp rfl).symm

theorem formula (h : Smooth a x) (i : Nonsingular a x) :
    Formula a x (R a x) (fun z y => conn a x z y) := by
  constructor
  · intro b c d
    change 2 * coeff a x (conn a x b c) d = _
    rw [conn_apply,i.eq,h.first,h.first,h.first]
    change 2 * ((_+_-_)/2 : ℝ) = _
    ring
  intro l n u w
  simp only [h.second]
  rfl

#print axioms formula
#print axioms nonsingular
end PC3461.Ricci
end
