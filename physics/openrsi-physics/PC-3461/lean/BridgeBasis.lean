import BridgeClock

/- Use the constant generator selected by the horizon equation as the first angle. The determinant is one. The input periods undergo its inverse basis change. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

def basis (M : Mat) (u : M.det=1) : Orbit.Basis where
  toFun v := M⁻¹ *ᵥ ![v.1,v.2]
  invFun v := ((M *ᵥ v) 0,(M *ᵥ v) 1)
  left_inv v := by
    dsimp only
    rw [Polar.multiply u]
    rfl
  right_inv v := by
    have eq : ![(M *ᵥ v) 0,(M *ᵥ v) 1] = M *ᵥ v := by ext i; fin_cases i <;> rfl
    dsimp only
    rw [eq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (u ▸ isUnit_one),one_mulVec]
  map_add' v w := by
    rw [← Matrix.mulVec_add]
    congr 1
    ext i
    fin_cases i <;> rfl
  map_smul' c v := by
    change M⁻¹ *ᵥ ![c*v.1,c*v.2] = c • (M⁻¹ *ᵥ ![v.1,v.2])
    rw [← Matrix.mulVec_smul]
    congr 1
    ext i
    fin_cases i <;> rfl

theorem vector_angle (M : Mat) (u : M.det=1) (P : Rod) :
    basis M u (vector P) = M⁻¹ *ᵥ rod P := rfl

theorem original_angle (M : Mat) (u : M.det=1) (v : Vec) :
    basis M u (v 0,v 1) = M⁻¹ *ᵥ v := by
  have e : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
  change M⁻¹ *ᵥ ![_,_] = _
  rw [e]

structure Gauge (k : Track a d) (Λ : ℝ) where
  i : Input k.raw
  M : Mat
  orientation : M.det=1
  constant : ∀ x ∈ Ioo 0 k.raw.b,
    Section.generator i.data (Raw.Geometry.beta k.raw) x = M.col 0
  angular : ∀ x ∈ Icc 0 k.raw.b,
    (change M i.data).hAngular x = Mᵀ *ᵥ Raw.Geometry.beta k.raw x
  P : Rod
  Q : Rod
  left : k.Foot 1 P
  right : k.Foot (-1) Q
  l : Line.AxisAt (k.path 0) P
  r : Line.AxisAt (k.path k.L) Q
  regular : RegularSphericalData 0 k.raw.b (change M i.data)
  vacuum : VacuumEquations Λ 0 k.raw.b (change M i.data)
  axis_l : RegularAxis 0 k.raw.b 0 (change M i.data) (basis M orientation (vector P))
  axis_r : RegularAxis 0 k.raw.b k.raw.b (change M i.data) (basis M orientation (vector Q))

variable [ContinuousVAdd Torus H] [T2Space H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}

theorem fix_gauge (h : Distance.Equation Λ k.raw) (hl : Λ<0) (cov : IsCoveringMap π)
    (surj : Function.Surjective π) : Nonempty (Gauge k Λ) := by
  obtain ⟨P,Q,i,w,v,l,r,_,lp,rq⟩ := k.full_boundary cov surj
  obtain ⟨M,hm,c,u,le,ri,reg,vac⟩ := h.choose i.geometry hl
  change RegularAxis _ _ _ _ (M⁻¹ *ᵥ i.left.u) at le
  change RegularAxis _ _ _ _ (M⁻¹ *ᵥ i.right.u) at ri
  rw [w] at le
  rw [v] at ri
  exact ⟨⟨i,M,hm,c,u,P,Q,lp,rq,l,r,reg,vac,le,ri⟩⟩

#print axioms vector_angle
#print axioms original_angle
#print axioms fix_gauge
end PC3461.Bridge
end
