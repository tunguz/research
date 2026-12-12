import AdSNormal

/- The lowered Christoffel symbols and curvature tensor in a regular
coordinate chart. The hypotheses on the metric jets are multilinearity
and symmetry in the derivative slots and the metric slots. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.AdSRiemann
open AdSGeometry AdSNormal LensBoost

set_option synthInstance.maxHeartbeats 500000
private abbrev Form := E →L[ℝ] E →L[ℝ] ℝ
local instance iF : NormedAddCommGroup Form := inferInstance
local instance iF' : NormedSpace ℝ Form := inferInstance
private abbrev Jet := E →L[ℝ] Form
local instance iG : NormedAddCommGroup Jet := inferInstance
local instance iG' : NormedSpace ℝ Jet := inferInstance
private abbrev Jet₂ := E →L[ℝ] Jet
private abbrev Dual := E →ₗ[ℝ] ℝ
private abbrev Connection := E →ₗ[ℝ] E →ₗ[ℝ] E

private def lower (A : Jet) (i j : E) : Dual where
  toFun z := (A i j z + A j i z - A z i j) / 2
  map_add' := by
    intros
    simp only [map_add,add_apply]
    ring
  map_smul' := by
    intros
    simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

private def christoffel (A : Jet) (D : E ≃ₗ[ℝ] Dual) : Connection := by
  refine LinearMap.mk₂ ℝ (fun i j => D.symm (lower A i j)) ?_ ?_ ?_ ?_
  all_goals
    intros
    first | rw [← map_add] | rw [← map_smul]
    apply congrArg D.symm
    apply LinearMap.ext
    intro z
    simp only [lower,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring

variable {a : Chart} {x : E}

private theorem bijective (reg : Regular a x) (sym : ∀ u w, a.g x u w = a.g x w u) :
    Function.Bijective (a.g x) := by
  have inj : Function.Injective (a.g x) := by
    intro u w eq
    apply sub_eq_zero.mp
    apply nondegenerate reg sym
    intro z
    rw [map_sub,eq,sub_self,LinearMap.zero_apply]
  have dim : Module.finrank ℝ E = Module.finrank ℝ Dual := by
    unfold Dual
    rw [Module.finrank_linearMap_self]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

private def entry (B : Jet₂) (g : AdSGeometry.Metric) (C : Connection)
    (l n u w : E) : ℝ :=
  (B u n l w + B w l n u - B w n l u - B u l n w)/2 +
    g (C l w) (C n u) - g (C l u) (C n w)

private def tensor (B : Jet₂) (g : AdSGeometry.Metric) (C : Connection) : Tensor4 E := by
  refine LinearMap.mk₂ ℝ (fun l n => LinearMap.mk₂ ℝ (entry B g C l n)
    ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
  all_goals
    intros
    try apply LinearMap.ext; intro u; apply LinearMap.ext; intro w
    simp only [entry,LinearMap.mk₂_apply,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,add_apply,smul_apply,smul_eq_mul]
    ring

private theorem laws (B : Jet₂) (g : AdSGeometry.Metric) (C : Connection)
    (bs : ∀ u v i j, B u v i j = B v u i j)
    (bm : ∀ u v i j, B u v i j = B u v j i)
    (gs : ∀ i j, g i j = g j i) (cs : ∀ i j, C i j = C j i) :
    Curvature (tensor B g C) := by
  have value (l n u w : E) : tensor B g C l n u w = entry B g C l n u w := rfl
  constructor <;> intros <;> simp only [value,entry,bs,bm,gs,cs] <;> ring

/-- Nondegeneracy of the adapted metric and the two symmetric metric
jets suffice to construct the Christoffel symbols and a multilinear
curvature tensor satisfying the coordinate equations, both skew
symmetries, pair interchange and the first Bianchi identity. -/
theorem exists_curvature (reg : Regular a x) (sym : ∀ b c, a.g x b c = a.g x c b)
    (d1 : ∃ A : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ, ∀ u i j, dg a x u i j = A u i j)
    (d2 : ∃ A : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ,
      ∀ u p i j, ddg a x u p i j = A u p i j)
    (ds : ∀ u i j, dg a x u i j = dg a x u j i)
    (dds : ∀ u p i j, ddg a x u p i j = ddg a x p u i j)
    (ddm : ∀ u p i j, ddg a x u p i j = ddg a x u p j i) :
    ∃ (R : Tensor4 E) (Γ : E → E → E), Formula a x R Γ ∧ Curvature R := by
  obtain ⟨A,hA⟩ := d1
  obtain ⟨B,hB⟩ := d2
  let D := LinearEquiv.ofBijective (a.g x) (bijective reg sym)
  let C := christoffel A D
  have val (i j : E) : a.g x (C i j) = lower A i j := D.apply_symm_apply _
  have cs (i j : E) : C i j = C j i := by
    apply (bijective reg sym).1
    rw [val, val]
    apply LinearMap.ext
    intro z
    change (A i j z + A j i z - A z i j)/2 = (A j i z + A i j z - A z j i)/2
    rw [add_comm, ← hA z, ← hA z, ds z i j]
  refine ⟨tensor B (a.g x) C, fun i j => C i j, ⟨?_,?_⟩,laws B _ _ ?_ ?_ sym cs⟩
  · intro i j z
    rw [val,hA,hA,hA]
    change 2 * ((A i j z + A j i z - A z i j)/2) = _
    ring
  · intro l n u w
    simp only [hB]
    rfl
  · intro u p i j
    rw [← hB,← hB,dds]
  · intro u p i j
    rw [← hB,← hB,ddm]

#print axioms exists_curvature
end PC3461.AdSRiemann
end
